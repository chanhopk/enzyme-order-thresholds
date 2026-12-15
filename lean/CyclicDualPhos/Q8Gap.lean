module

public import CyclicDualPhos.Q8Phase

set_option linter.style.header false

@[expose] public section
noncomputable section
namespace CyclicDualPhos.Q8
variable {s : ℂ} {t : ℝ} {m : ℕ} {w : List Bool} {v : Port}

lemma separation (s : ℂ) (n : ℕ) :
    1/2 ≤ ‖1-phase s 6^n‖ ∨ 1/2 ≤ ‖-1-phase s 2^n‖ := by
  let x := phase s 2^n
  have u : ‖x‖ = 1 := by simp [x,norm_pow,phase_unit]
  have cube : phase s 6^n = x^3 := by
    have q : phase s 6 = (phase s 2)^3 := by
      unfold phase
      rw [← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [q,pow_right_comm]
  rw [cube]
  change _ ∨ 1/2 ≤ ‖-1-x‖
  have b : ‖x^2-x+1‖ ≤ 3 := by
    apply (norm_add_le ..).trans
    apply (add_le_add (norm_sub_le ..) le_rfl).trans
    rw [norm_pow,u,norm_one]; norm_num
  have k : (2:ℝ) ≤ ‖1-x^3‖+3*‖-1-x‖ := by
    have a := norm_sub_le (1-x^3) ((x^2-x+1)*(-1-x))
    rw [show 1-x^3-(x^2-x+1)*(-1-x)=(2:ℂ) by ring,norm_mul,
      show ‖(2:ℂ)‖=2 by norm_num] at a
    exact a.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right b (norm_nonneg _)))
  by_contra! h
  linarith [h.1,h.2]

lemma norms (v : Port) : ‖plus v‖ ≤ size v ∧ ‖minus v‖ ≤ size v ∧ ‖v.2‖ ≤ size v := by
  have a := size_sq v
  have b := a.trans (energy_id v)
  have c : 0 ≤ size v := Real.sqrt_nonneg _
  unfold energy at a
  refine ⟨?_,?_,?_⟩ <;> nlinarith [sq_nonneg ‖plus v‖,sq_nonneg ‖minus v‖,
    sq_nonneg ‖v.1‖,sq_nonneg ‖v.2‖]

lemma Run.small_mix (H : Run s t m w v) {l : List Bool} (sub : l <:+ w) :
    mix (product t s l v) ≤ 8000*((w.length:ℝ)*t+m)*‖s‖*energy v := by
  obtain ⟨d,hd,_,he⟩ := H.tail
  obtain ⟨a,b⟩ := H.track (List.suffix_refl w)
  have h := mul_le_mul hd (norms v).2.2 (norm_nonneg _) (by positivity)
  have bnd : ‖d*v.2‖ ≤ 5*m*‖s‖*size v := by rw [norm_mul]; exact h
  let R := 800*((w.length:ℝ)*t+m)*‖s‖*size v
  have ht := H.ht
  have vp := size_pos H.hv
  have mr : 0 ≤ (m:ℝ)*‖s‖*size v := by positivity
  have ll : (l.length:ℝ) ≤ w.length := by exact_mod_cast sub.length_le
  have lb : (l.length:ℝ)*(800*t*‖s‖*size v) ≤ R := by
    unfold R
    linarith [mul_le_mul_of_nonneg_right ll (show 0 ≤ 800*t*‖s‖*size v by positivity)]
  have left : ‖1-phase s 6^w.length‖*‖plus v‖ ≤ R := by
    rw [← norm_mul,show (1-phase s 6^w.length)*plus v =
      plus (product t s w v)-phase s 6^w.length*plus v-d*v.2 by rw [he]; unfold plus; ring]
    apply (norm_sub_le ..).trans
    unfold R
    linarith
  have right : ‖-1-phase s 2^w.length‖*‖minus v‖ ≤ R := by
    rw [← norm_mul,show (-1-phase s 2^w.length)*minus v =
      minus (product t s w v)-phase s 2^w.length*minus v-d*v.2 by rw [he]; unfold minus; ring]
    apply (norm_sub_le ..).trans
    unfold R
    linarith
  have helper (x y q : ℂ) (hu : ‖q‖=1) (f : ‖x-q*y‖ ≤ R)
      (small : ‖y‖ ≤ 2*R) : ‖x‖ ≤ 3*R := by
    have hq := norm_le_norm_sub_add x (q*y)
    rw [norm_mul,hu] at hq
    linarith
  obtain ⟨aa,bb⟩ := H.track sub
  obtain ⟨la,lb'⟩ := H.radius sub
  have prod : mix (product t s l v) ≤ 3*R*(3*size v) := by
    rcases separation s w.length with f|f
    · have sm := helper _ _ (phase s 6^l.length) (by rw [norm_pow,phase_unit,one_pow]) (aa.trans lb)
        (by linarith [mul_le_mul_of_nonneg_right f (norm_nonneg (plus v))])
      exact mul_le_mul sm lb' (norm_nonneg _) ((norm_nonneg _).trans sm)
    · have sm := helper _ _ (phase s 2^l.length) (by rw [norm_pow,phase_unit,one_pow]) (bb.trans lb)
        (by linarith [mul_le_mul_of_nonneg_right f (norm_nonneg (minus v))])
      unfold mix
      rw [mul_comm]
      exact mul_le_mul sm la (norm_nonneg _) ((norm_nonneg _).trans sm)
  apply prod.trans
  rw [← size_sq v]
  unfold R
  linarith [show 0 ≤ ((w.length:ℝ)*t+m)*‖s‖*size v^2 by positivity]
end CyclicDualPhos.Q8
