module
public import CyclicDualPhos.Q8Limits
public import CyclicDualPhos.Q8Resonances
public import CyclicDualPhos.Q8RunGain
set_option linter.style.header false
@[expose] public section
namespace CyclicDualPhos.Q8
open Filter Topology
open Edge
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
  have H := regime_of hk hm hs hl
  constructor
  · intro h
    have h2 : edge b < 2 := by
      cases b <;> simp only [edge, Bool.false_eq_true, ↓reduceIte] <;> linarith [Real.pi_lt_d2]
    exact H.protect b (lt_trans h h2) (fun i => (ht i).1)
      (fun hs' ht' sm => run_gain hs' ht' sm) simple
      (fun hc hn => below hc hn hL b h)
  · intro h
    obtain ⟨z,hc,hn,hs'⟩ := above b h
    exact H.growing b z hc (simple hc) hn hs'
end CyclicDualPhos.Q8
