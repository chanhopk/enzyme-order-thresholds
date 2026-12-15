module

public import CyclicDualPhos.Q8Pair

set_option linter.style.header false

@[expose] public section
noncomputable section
namespace CyclicDualPhos.Q8

lemma off_sq (k : ℝ) (s : ℂ) (hk : 0 ≤ k) (hu : k ≤ 5) :
    ‖off k s‖^2 ≤ 20*reserve ‖s‖ := by
  have h : ‖(k:ℂ)+s/2‖ ≤ 5+‖s‖/2 := by
    apply le_trans (norm_add_le ..)
    simpa [norm_div,abs_of_nonneg hk] using
      (show ‖(k:ℂ)‖+‖s/2‖ ≤ 5+‖s‖/2 by
        simp [abs_of_nonneg hk,hu])
  have g : ‖(k:ℂ)+s/2‖^2 ≤ 50+‖s‖^2/2 := by
    nlinarith [sq_nonneg (5-‖s‖/2),norm_nonneg ((k:ℂ)+s/2)]
  unfold off reserve
  rw [norm_mul,mul_pow]
  nlinarith [mul_le_mul_of_nonneg_left g (sq_nonneg ‖s‖),
    sq_nonneg ‖s‖,sq_nonneg (‖s‖^2)]

lemma term_budget {t : ℝ} (ht : 0 ≤ t) (h : t ≤ 1/1000) (s : ℂ) (x : ℂ)
    (hx : ‖x‖^2 ≤ 20*reserve ‖s‖) :
    ‖(t:ℂ)^2*off 1 s*off 5 s‖ ≤ reserve ‖s‖/4 ∧
    ‖4*(t:ℂ)*s*x‖ ≤ reserve ‖s‖/4 := by
  have a := off_sq 1 s (by norm_num) (by norm_num)
  have b := off_sq 5 s (by norm_num) (by norm_num)
  have u : 0 ≤ reserve ‖s‖ := by unfold reserve; positivity
  have v : ‖s‖^2 ≤ reserve ‖s‖ := by
    unfold reserve; nlinarith [sq_nonneg ‖s‖,sq_nonneg (‖s‖^2)]
  have l : ‖off 1 s‖*‖off 5 s‖ ≤ 20*reserve ‖s‖ := by
    nlinarith [sq_nonneg (‖off 1 s‖-‖off 5 s‖)]
  have j : ‖s‖*‖x‖ ≤ 11*reserve ‖s‖ := by
    nlinarith [sq_nonneg (‖s‖-‖x‖)]
  simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht,
    show ‖(4:ℂ)‖ = (4:ℝ) by norm_num, mul_assoc]
  constructor
  · calc
      _ ≤ (1/1000:ℝ)^2 * (20*reserve ‖s‖) := by gcongr
      _ ≤ _ := by linarith
  · calc
      _ ≤ 4 * ((1/1000:ℝ)*(11*reserve ‖s‖)) := by gcongr
      _ ≤ _ := by linarith

lemma lower_row (q : ℝ) (a b c x y z : ℂ) (ha : 1+q ≤ ‖a‖^2)
    (hb : ‖b‖ ≤ q/4) (hc : ‖c‖ ≤ q/4) (e : z=a^2*x-b*x+c*y) :
    (1+q)*‖x‖ ≤ ‖z‖ + q/4*‖x‖ + q/4*‖y‖ := by
  have k : a^2*x = z+b*x-c*y := by rw [e]; ring
  calc
    _ ≤ ‖a^2*x‖ := by rw [norm_mul,norm_pow]; gcongr
    _ ≤ ‖z+b*x‖ + ‖c*y‖ := by rw [k]; exact norm_sub_le ..
    _ ≤ ‖z‖ + ‖b*x‖ + ‖c*y‖ := by gcongr; exact norm_add_le ..
    _ ≤ _ := by rw [norm_mul,norm_mul]; gcongr

lemma twice_growth {t : ℝ} (ht : 0 ≤ t) (h : t ≤ 1/1000)
    {s : ℂ} (hs : 0 ≤ s.re) (ne : s ≠ 0) (v : Port) (vp : 0 < energy v) :
    energy v < energy (twice t s v) := by
  obtain ⟨a,b⟩ := pair_formula t s v
  obtain ⟨d,u⟩ := term_budget ht h s (off 1 s) (off_sq 1 s (by norm_num) (by norm_num))
  have w := (term_budget ht h s (off 5 s) (off_sq 5 s (by norm_num) (by norm_num))).2
  have l := lower_row _ _ _ (-(4*(t:ℂ)*s*off 1 s)) (plus v) (minus v)
    (plus (twice t s v)) (base_lower 6 s (by norm_num) hs) d
    (by rw [norm_neg]; exact u) (by rw [a]; ring)
  have r := lower_row _ _ _ _ _ _ _ (base_lower 2 s (by norm_num) hs) d w b
  have q := reserve_pos ne
  unfold energy at *
  have L := mul_le_mul_of_nonneg_right l (norm_nonneg (plus v))
  have R := mul_le_mul_of_nonneg_right r (norm_nonneg (minus v))
  nlinarith only [L,R,mul_pos q vp,
    mul_nonneg q.le (sq_nonneg (‖plus v‖-‖minus v‖)),
    sq_nonneg (‖plus (twice t s v)‖-‖plus v‖),
    sq_nonneg (‖minus (twice t s v)‖-‖minus v‖)]

theorem alternating : ∃ N : ℕ, ∀ k m : ℕ, 0 < k → N ≤ m → stable m (alt k) (8/m) := by
  refine ⟨8000,?_⟩
  intro k m hk hm s hmode
  by_contra! hs
  have hlen := (inventory k).1
  have nw : alt k ≠ [] := by intro e; rw [e] at hlen; simp at hlen; omega
  obtain ⟨ne,v,hv,e⟩ := (mode_iff nw).mp hmode
  have small : (8:ℝ)/m ≤ 1/1000 := by
    have h : (8000:ℝ) ≤ m := by exact_mod_cast hm
    apply (div_le_iff₀ (by linarith : (0:ℝ)<m)).mpr
    linarith
  have P := epos hv
  have inc := twice_growth (by positivity) small hs ne
  have grow : ∀ j, 0 < j → energy v < energy (product (8/m) s (alt j) v) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro _
      have le : energy v ≤ energy (product (8/m) s (alt j) v) := by
        by_cases hj : j = 0
        · subst j; exact le_rfl
        exact (ih (Nat.pos_of_ne_zero hj)).le
      have ha := inc _ (P.trans_le le)
      have hb := inc _ ((P.trans_le le).trans ha)
      simpa only [alt,product,List.foldr_cons,twice,delta,Bool.false_eq_true,ite_true,ite_false,Complex.ofReal_neg] using
        le.trans_lt (ha.trans hb)
  exact (not_lt.mpr (terminal_energy hs e)) (grow k hk)
end CyclicDualPhos.Q8
