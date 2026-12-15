module

public import CyclicDualPhos.Q8Model

set_option linter.style.header false

@[expose] public section
namespace CyclicDualPhos.Q8
/-- Rectangular eventuality in 1/m and m/n, so in particular along every
sequence in the short-return regime. The infimum is taken only when inhabited. -/
theorem return_scale :
    ∃ c C η : ℝ, ∃ M : ℕ, 0 < c ∧ 0 < C ∧ 0 < η ∧
    ∀ n m : ℕ, 0 < n → 4 ∣ n → 0 < m → M ≤ m → (m:ℝ) < η*n →
      (contrasts n m).Nonempty ∧
      c/m ≤ sInf (contrasts n m) ∧ sInf (contrasts n m) ≤ C/m := by
  sorry
end CyclicDualPhos.Q8
