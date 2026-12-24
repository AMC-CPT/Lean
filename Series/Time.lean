module

public import Mathlib

@[expose] public section
noncomputable section
namespace Series

/-- PMx 6, line 473. None denotes NA after numeric conversion.
    Removing NA comparisons is equivalent to counting them as zero. -/
def backward : List (Option ℝ) → ℕ
  | some t :: some u :: xs => (if u < t then 1 else 0) + backward (some u :: xs)
  | _ :: xs => backward xs
  | [] => 0

theorem missing_times (n : ℕ) : backward (List.replicate n none) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, backward, ih]

theorem all_parse_failed (xs : List String) (parse : String → Option ℝ)
    (h : ∀ x ∈ xs, parse x = none) : backward (xs.map parse) = 0 := by
  have e : xs.map parse = List.replicate xs.length none := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      rw [List.map_cons, List.length_cons, List.replicate_succ, h a (by simp),
        ih (fun x hx => h x (by simp [hx]))]
  rw [e, missing_times]

theorem reversal_control :
    backward [some 540, some 480, some 510] = 1 ∧ backward [none,none,none] = 0 := by
  norm_num [backward]

end Series
end
end
