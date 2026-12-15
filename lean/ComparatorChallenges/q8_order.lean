module

public import CyclicDualPhos.Q8Model

set_option linter.style.header false

@[expose] public section
namespace CyclicDualPhos.Q8
theorem protected_order :
    ∃ c : ℝ, 0 < c ∧ ∀ (m : ℕ) (w : List Bool) (t : ℝ),
      w ≠ [] → 0 ≤ t → t < 1 → (1+(m:ℝ))*t < c → stable m w t := by
  sorry

end CyclicDualPhos.Q8
