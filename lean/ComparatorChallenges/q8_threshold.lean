module
public import CyclicDualPhos.Q8Model
public import Mathlib.Analysis.Real.Pi.Bounds

set_option linter.style.header false
@[expose] public section
namespace CyclicDualPhos.Q8
open Filter Topology
/-- Unit turnover and dissociation, Q8 fixed-total linear modes.
n i = 4 * k i. true puts the larger Michaelis constant first at the two ends.
All inequalities are strict. This target says nothing about the critical case. -/
theorem orientation_threshold
    (k m : ℕ → ℕ) (t : ℕ → ℝ) (L : ℝ)
    (hk : ∀ i, 0 < k i) (hm : Tendsto m atTop atTop)
    (hs : Tendsto (fun i => (m i : ℝ) / (4 * (k i : ℝ))) atTop (𝓝 0))
    (ht : ∀ i, 0 ≤ t i ∧ t i < 1)
    (hL : 0 ≤ L) (hl : Tendsto (fun i => (m i : ℝ) * t i) atTop (𝓝 L))
    (b : Bool) :
    let c := if b then 9 * Real.pi / 16 else 3 * Real.pi / 16
    let w := fun i => List.replicate (k i) b ++ List.replicate (2 * k i) (!b) ++
      List.replicate (k i) b
    (L < c → ∀ᶠ i in atTop, stable (m i) (w i) (t i)) ∧
    (c < L → ∀ᶠ i in atTop, ∃ s : ℂ, mode (m i) (w i) (t i) s ∧ 0 < s.re) := by
  sorry
end CyclicDualPhos.Q8
