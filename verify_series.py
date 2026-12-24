"""Run in the package directory with 'lake env python verify_series.py' after 'lake build Series'."""
from concurrent.futures import ThreadPoolExecutor
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
SOURCE = ROOT / 'Series'
OUT = ROOT / '.lake' / 'verification.json'
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
CLI = ['lean', '-DwarningAsError=true']


def run(cmd, data=None):
    p = subprocess.run(cmd, cwd=ROOT, input=data, text=True, encoding='utf-8',
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if p.returncode or re.search(r'(?i)\b(?:sorryAx|warning:|error:)', p.stdout):
        raise SystemExit(f"Failed {cmd}: {p.returncode}\n{p.stdout}")
    return p.stdout


def check(path):
    rel = path.relative_to(ROOT).as_posix()
    src = path.read_text(encoding='utf-8')
    if re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b', src):
        raise SystemExit(f'Unverified term in {rel}')
    names = re.findall(r'^theorem\s+([^\s({:]+)', src, re.M)
    if path.parent == SOURCE and not names:
        raise SystemExit(f'No declarations in {rel}')
    run(CLI + [rel])
    print(f'PASS  {rel}  ({len(names)})', flush=True)
    return rel, {'sha256_lf': sha256(src.encode()).hexdigest(), 'theorems': names}


def main():
    sys.stdout.reconfigure(encoding='utf-8')
    files = [ROOT / 'SumDeviations.lean'] + sorted(SOURCE.glob('*.lean')) + [ROOT / 'Series.lean', ROOT / 'SeriesTests.lean']
    with ThreadPoolExecutor(max_workers=3) as pool:
        modules = dict(pool.map(check, files))
    names = [n for item in modules.values() for n in item['theorems']]
    if not names or len(names) != len(set(names)):
        raise SystemExit('Expected distinct named theorems')
    # Import the compiled library in a fresh process. Check every named theorem.
    audit = 'module\nimport Series\n#print axioms sum_deviations\n' + ''.join(f'#print axioms Series.{n}\n' for n in names)
    result = run(CLI + ['--stdin'], audit)
    deps = {}
    for line in result.splitlines():
        if line.startswith("'sum_deviations' depends on axioms: "):
            core=set(line.partition('[')[2].rstrip(']').split(', '))
            if not core <= ALLOWED:
                raise SystemExit(f'Unexpected prerequisites: {core}')
            continue
        match = re.fullmatch(r"'Series\.([^']+)' depends on axioms: \[(.*)\]", line)
        if match:
            deps[match[1]] = sorted(set(match[2].split(', ')))
        elif match := re.fullmatch(r"'Series\.([^']+)' does not depend on any axioms", line):
            deps[match[1]] = []
        elif line.strip():
            raise SystemExit(f'Unexpected audit output: {line}')
    if not any(line.startswith("'sum_deviations' depends on axioms: ") for line in result.splitlines()):
        raise SystemExit('Missing sum_deviations')
    if set(names) != deps.keys() or any(not set(ax) <= ALLOWED for ax in deps.values()):
        raise SystemExit(f'Failed dependency check: {set(names) ^ deps.keys()} {deps}')
    pkgs = json.loads((ROOT / 'lake-manifest.json').read_text(encoding='utf-8'))['packages']
    report = {
        'lean': run(['lean', '--version']).strip(),
        'mathlib': next(p['rev'] for p in pkgs if p['name'] == 'mathlib'),
        'commands': ['lake build Series', 'lake env python verify_series.py'],
        'strict_lean_recheck': True,
        'named_theorems': len(names),
        'examples': len(re.findall(r'^example ', files[-1].read_text(encoding='utf-8'), re.M)),
        'modules': modules,
        'dependencies': deps
    }
    OUT.write_text(json.dumps(report, ensure_ascii=False, indent=2) + '\n', encoding='utf-8')
    print(f'PASS  {len(names)} declarations, {report["examples"]} examples. {OUT.name}')


if __name__ == '__main__':
    main()
