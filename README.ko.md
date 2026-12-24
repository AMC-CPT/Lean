# 네 권의 교재를 위한 Lean 증명

[![Lean](https://github.com/AMC-CPT/Lean/actions/workflows/lean.yml/badge.svg)](https://github.com/AMC-CPT/Lean/actions/workflows/lean.yml) · [English](README.md)

네 권에서 함께 사용하는 수학적 결과를 모았습니다. 각 책의 `Lean/` 폴더에는 장별 안내와 독립적으로 빌드할 수 있는 프로젝트가 있습니다. 책별 링크를 누르면 해당 판본에 연결된 증명과 가정을 확인할 수 있습니다.

| 교재별 안내 | 먼저 읽을 증명 |
| --- | --- |
| [약동학 with R](https://github.com/AMC-CPT/PKwR/blob/main/Lean/README.ko.md) | [임의 개수의 말초 구획에서 근의 실수성과 음성](Series/Mammillary.lean) |
| [임상시험에서의 과학적 추론 with R](https://github.com/AMC-CPT/CTDA/blob/main/Lean/README.ko.md) | [표본분산의 비편향성과 가중평균의 분산](Series/Sampling.lean) |
| [과학 계산 with R](https://github.com/AMC-CPT/SciCompR/blob/main/Lean/README.ko.md) | [테일러 전개와 매끄러운 함수의 반례](Series/Expansions.lean) |
| [계량약리학 with NONMEM and R](https://github.com/AMC-CPT/PMx/blob/main/Lean/README.ko.md) | [민감도, turnover 모형, 생존함수](Series/PMx.lean) |

## 직접 확인하기

Git과 [Elan](https://github.com/leanprover/elan)을 설치하고 아래 명령을 실행합니다. 처음에는 Mathlib 캐시를 받기 위해 수 GB의 여유 공간이 필요합니다.

```sh
git clone https://github.com/AMC-CPT/Lean.git
cd Lean
lake exe cache get
lake build
lake env lean -DwarningAsError=true SeriesTests.lean
lake env python verify_series.py
```

검사 도구는 Python 3를 사용합니다. 환경에 따라 `python` 대신 `python3`를 사용합니다. VS Code에서는 복제한 폴더를 열고 Lean 4 확장으로 [검사 예제](SeriesTests.lean)의 증명 단계를 살펴보세요.

## 확인 범위

[Series.lean](Series.lean)은 32개 모듈의 Lean 정리 295개를 묶습니다. 이 수에는 여러 책이 공유하는 보조정리도 들어갑니다. 기초가 되는 [편차 합 정리](SumDeviations.lean)와 검사 예제 9개는 별도로 관리합니다.

[검사 도구](verify_series.py)는 각 파일을 경고도 오류로 처리하는 설정으로 컴파일한 뒤 정리별 공리 의존성을 검사합니다. 허용한 공리는 `propext`, `Classical.choice`, `Quot.sound`입니다. 결과는 `.lake/verification.json`에 저장됩니다.

[정규표본과 피벗](Series/NormalSample.lean)에서는 표본평균과 잔차의 독립성을 이용해 잔차제곱합의 카이제곱 법칙을 유도하고, 이를 이용해 t 통계량과 두 독립 표본의 분산비 분포를 증명합니다. t 분포와 F 분포는 [독립인 확률변수의 비](Series/Pivots.lean)로 정의합니다. 정규평균의 분산을 아는 경우에는 가능도비 통계량의 분포도 정확히 구합니다. 일반 Wilks 정리의 점근분포는 남아 있습니다.

추가로 [경구 투여의 유일한 최대점](Series/PKDynamics.lean), [라플라스 변환의 유일성](Series/LawUniqueness.lean), [베타분포 누적확률과 이항 꼬리합](Series/BetaTail.lean), [직사각행렬의 특이값 분해](Series/Singular.lean), [계수 자료의 로그확률과 정보량](Series/Counts.lean)을 확인할 수 있습니다.

각 선언에 명시된 가정과 결론이 검증 범위입니다. 보조정리와 서로 공유하는 결과가 있으므로 Lean 선언 수와 교재의 정리 수는 다릅니다. 원문과의 대응, 계산 프로그램의 구현, 임상적 해석에는 별도 검토가 필요합니다.
