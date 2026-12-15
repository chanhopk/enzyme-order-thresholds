module

public import CyclicDualPhos.Q8Tail
public import Mathlib.Analysis.SpecialFunctions.Exp

set_option linter.style.header false

@[expose] public section
noncomputable section
namespace CyclicDualPhos.Q8

variable {s : ℂ} {t : ℝ} {m : ℕ} {w : List Bool} {v : Port}
def phase (s : ℂ) (k : ℝ) := Complex.exp (k*s.im*Complex.I)

lemma phase_unit (s : ℂ) (k : ℝ) : ‖phase s k‖ = 1 := by
  simp [phase,Complex.norm_exp]

lemma Run.approx (H : Run s t m w v) {k : ℝ} (h : 0 ≤ k) (u : k ≤ 6) :
    ‖base k s-phase s k‖ ≤ 240*t*‖s‖ := by
  let x : ℂ := (k:ℂ)*s.im*Complex.I
  have a : ‖x‖ ≤ 6*‖s‖ := by
    simp only [x,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg h]
    exact mul_le_mul u (Complex.abs_im_le_norm _) (abs_nonneg _) (by norm_num)
  have b := Complex.norm_exp_sub_one_sub_id_le (show ‖x‖ ≤ 1 by
    linarith [H.cut.1,H.small])
  have c : base k s - phase s k = (k:ℂ)*s.re + s^2/2 - (Complex.exp x - 1 - x) := by
    change (1+_+_)-Complex.exp x = _
    rw [show (k:ℂ)*s = (k:ℂ)*s.re + x by unfold x; rw [mul_assoc,← mul_add,
      Complex.re_add_im]]
    ring
  rw [c]
  apply (norm_sub_le ..).trans
  apply le_trans (add_le_add (norm_add_le ..) b)
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg h,
    abs_of_nonneg H.hs,norm_div,norm_pow,show ‖(2:ℂ)‖=2 by norm_num]
  nlinarith [mul_le_mul_of_nonneg_right H.cut.1 (norm_nonneg s),
    mul_le_mul_of_nonneg_right u H.hs,H.cut.2,norm_nonneg x,
    mul_nonneg H.ht (norm_nonneg s)]

def size (v : Port) := Real.sqrt (energy v)
lemma size_pos (hv : v ≠ 0) : 0 < size v := Real.sqrt_pos.mpr (epos hv)
lemma size_sq (v : Port) : size v ^ 2 = energy v := Real.sq_sqrt (e_nonneg v)

lemma Run.radius (H : Run s t m w v) {l : List Bool} (sub : l <:+ w) :
    ‖plus (product t s l v)‖ ≤ 3*size v ∧ ‖minus (product t s l v)‖ ≤ 3*size v := by
  have e := (H.window sub).2
  rw [← size_sq v] at e
  unfold energy at e
  have p := size_pos H.hv
  constructor <;> nlinarith [sq_nonneg ‖plus (product t s l v)‖,
    sq_nonneg ‖minus (product t s l v)‖]

lemma Run.error (H : Run s t m w v) {k a : ℝ} (hk : 0 ≤ k) (ku : k ≤ 6)
    (ha : 0 ≤ a) (au : a ≤ 5) (j : Bool) (x y : ℂ)
    (hx : ‖x‖ ≤ 3*size v) (hy : ‖y‖ ≤ 3*size v) :
    ‖base k s*x + delta t j*off a s*y - phase s k*x‖ ≤ 800*t*‖s‖*size v := by
  have b : ‖off a s‖ ≤ 6*‖s‖ := by
    rw [off,norm_mul,mul_comm (6:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg s)
    apply le_trans (norm_add_le ..)
    simp only [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha,
      show ‖(2:ℂ)‖=2 by norm_num]
    linarith [H.small,H.cut.1]
  rw [show base k s*x + delta t j*off a s*y - phase s k*x =
      (base k s-phase s k)*x+delta t j*off a s*y by ring]
  apply (norm_add_le ..).trans
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,delta_abs H.ht]
  have ht := H.ht
  have p := size_pos H.hv
  calc
    _ ≤ 240*t*‖s‖*(3*size v)+ t*(6*‖s‖)*(3*size v) :=
      add_le_add (mul_le_mul (H.approx hk ku) hx (norm_nonneg _) (by positivity))
        (mul_le_mul (mul_le_mul_of_nonneg_left b ht) hy (norm_nonneg _) (by positivity))
    _ ≤ _ := by linarith [mul_nonneg (mul_nonneg ht (norm_nonneg s)) p.le]

lemma next_phase (k : ℝ) (s : ℂ) (x y z : ℂ) (n : ℕ) (b : ℝ)
    (h : ‖x-phase s k*y‖ ≤ b) (a : ‖y-phase s k^n*z‖ ≤ n*b) :
    ‖x-phase s k^(n+1)*z‖ ≤ (↑(n+1:ℕ):ℝ)*b := by
  rw [pow_succ',mul_assoc,show x-phase s k*(phase s k^n*z) =
      x-phase s k*y + phase s k*(y-phase s k^n*z) by ring]
  apply (norm_add_le ..).trans
  rw [norm_mul,phase_unit,Nat.cast_succ]
  linarith

lemma Run.track (H : Run s t m w v) {l : List Bool} (sub : l <:+ w) :
    ‖plus (product t s l v)-phase s 6^l.length*plus v‖ ≤
      l.length*(800*t*‖s‖*size v) ∧
    ‖minus (product t s l v)-phase s 2^l.length*minus v‖ ≤
      l.length*(800*t*‖s‖*size v) := by
  induction l with
  | nil => simp [product]
  | cons j l ih =>
    have sl := (List.suffix_cons j l).trans sub
    obtain ⟨a,b⟩ := H.radius sl
    obtain ⟨c,d⟩ := ih sl
    change ‖plus (act s t j (product t s l v)) - _‖ ≤ _ ∧
      ‖minus (act s t j (product t s l v)) - _‖ ≤ _
    rw [(channel ..).1,(channel ..).2,List.length_cons]
    exact ⟨next_phase _ _ _ _ _ _ _ (H.error (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) j _ _ a b) c,
      next_phase _ _ _ _ _ _ _ (H.error (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) j _ _ b a) d⟩
end CyclicDualPhos.Q8
