module

public import CyclicDualPhos.Q8Gap
public import CyclicDualPhos.Q8Mixed

set_option linter.style.header false

@[expose] public section
noncomputable section
namespace CyclicDualPhos.Q8

set_option maxHeartbeats 1200000 in
theorem no_run {s : ℂ} {t : ℝ} {m : ℕ} {w : List Bool} {v : Port}
    (H : Run s t m w v) (tiny : (m:ℝ)*t ≤ 1/1000000000) : False := by
  have ev := epos H.hv
  have nr := norm_pos_iff.mpr H.ne
  have ht := H.ht
  have nw : (0:ℝ) < w.length := by exact_mod_cast List.length_pos_iff.mpr H.nw
  rcases le_total (w.length*t) (m:ℝ) with hs|hs
  · obtain ⟨l,hsub,k⟩ := H.alignment
    have p := H.small_mix hsub
    have z : 1 ≤ 60*t*(8000*(w.length*t+m)) := by
      apply le_of_mul_le_mul_right _ (mul_pos nr ev)
      linarith [mul_le_mul_of_nonneg_left p (by positivity : 0 ≤ 60*t)]
    nlinarith [mul_le_mul_of_nonneg_right hs ht]
  · obtain ⟨d,hd,hr,he⟩ := H.tail
    have g := grow H.hs H.ht H.small w v
    rw [he] at g
    have y : mix v ≤ 8000*(w.length*t+m)*‖s‖*energy v := by
      exact H.small_mix (l:=[]) List.nil_suffix
    have b : ‖d‖*mix v ≤ (5*m*‖s‖)*(8000*(w.length*t+m)*‖s‖*energy v) :=
      mul_le_mul hd y (by unfold mix; positivity) (by positivity)
    have j := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg d) hd 2) ev.le
    have z : (w.length:ℝ)/5 ≤ 6*(5*m)*(8000*(w.length*t+m))+3*(5*m:ℝ)^2 := by
      apply le_of_mul_le_mul_right _ (mul_pos (pow_pos nr 2) ev)
      linarith only [tail_weight d hr v,g,b,j]
    linarith [mul_le_mul_of_nonneg_right hs (Nat.cast_nonneg (α:=ℝ) m),
      mul_le_mul_of_nonneg_left tiny nw.le]

theorem protected_order :
    ∃ c : ℝ, 0 < c ∧ ∀ (m : ℕ) (w : List Bool) (t : ℝ),
      w ≠ [] → 0 ≤ t → t < 1 → (1+(m:ℝ))*t < c → stable m w t := by
  refine ⟨1/1000000000,by norm_num,?_⟩
  intro m w t nw ht _ small s hm
  by_contra! hs
  obtain ⟨ne,v,hv,e⟩ := (mode_iff nw).mp hm
  have st : t ≤ 1/1000 := by nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) ht]
  exact no_run ⟨hs,ne,ht,st,hv,nw,e⟩ (by linarith)

theorem scale_of_local_root (L : LocalRoot) :
    ∃ c C η : ℝ, ∃ M : ℕ, 0 < c ∧ 0 < C ∧ 0 < η ∧
    ∀ n m : ℕ, 0 < n → 4 ∣ n → 0 < m → M ≤ m → (m:ℝ) < η*n →
      (contrasts n m).Nonempty ∧
      c/m ≤ sInf (contrasts n m) ∧ sInf (contrasts n m) ≤ C/m :=
  scale_of_estimates protected_order alternating (branch_of_local L)

end CyclicDualPhos.Q8
