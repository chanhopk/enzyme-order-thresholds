module
public import CyclicDualPhos.Q8ThresholdData
/-! A near-identity wave variable removes the first-order coupling on a constant run. -/
@[expose] public section
noncomputable section
namespace CyclicDualPhos.Q8.Edge

variable {s : ℂ} {t : ℝ} {m : ℕ} {w : List Bool} {v : Port}
def cost (s : ℂ) (t : ℝ) := ‖s‖^2 + s.re + t^2*‖s‖

lemma phase_bound (hs : 0 ≤ s.re) {k : ℝ} (hk : 0 ≤ k) (ku : k ≤ 6)
    (hr : ‖s‖ ≤ 1/100) : ‖base k s-phase s k‖ ≤ 40*(‖s‖^2+s.re) := by
  let x : ℂ := (k:ℂ)*s.im*Complex.I
  have a : ‖x‖ ≤ 6*‖s‖ := by
    simp only [x,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg hk]
    exact mul_le_mul ku (Complex.abs_im_le_norm _) (abs_nonneg _) (by norm_num)
  have b := Complex.norm_exp_sub_one_sub_id_le (show ‖x‖ ≤ 1 by linarith)
  have c : base k s - phase s k = (k:ℂ)*s.re + s^2/2 - (Complex.exp x - 1 - x) := by
    change (1+_+_)-Complex.exp x = _
    rw [show (k:ℂ)*s = (k:ℂ)*s.re + x by unfold x; rw [mul_assoc,← mul_add,Complex.re_add_im]]
    ring
  rw [c]
  apply (norm_sub_le ..).trans
  apply le_trans (add_le_add (norm_add_le ..) b)
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hk,
    abs_of_nonneg hs,norm_div, norm_pow,show ‖(2:ℂ)‖=2 by norm_num]
  nlinarith [mul_le_mul_of_nonneg_right ku hs,norm_nonneg x]

lemma correction_le {c : ℝ} (hc : |c| ≤ 2) {y : ℂ}
    (hy : ‖y‖ ≤ 3*size v) (ht : 0 ≤ t) (j : Bool) :
    ‖(delta t j:ℂ)*c*y‖ ≤ 6*t*size v := by
  simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs,delta_abs ht]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hc ht) hy (norm_nonneg _) (by positivity)).trans
    (by linarith)

set_option maxHeartbeats 1200000 in
lemma corrected_step (H : Run s t m w v) (j : Bool)
    (k l a b c : ℝ) (hk : 0 ≤ k) (ku : k ≤ 6) (hb : 0 ≤ b) (bu : b ≤ 5)
    (hc : |c| ≤ 2) (eq : a=c*(k-l)) (x y : ℂ)
    (hx : ‖x‖ ≤ 3*size v) (hy : ‖y‖ ≤ 3*size v) :
    ‖(base k s*x + delta t j*off a s*y) +
       (delta t j:ℂ)*c*(base l s*y+delta t j*off b s*x)
       -phase s k*(x+(delta t j:ℂ)*c*y)‖ ≤ 300*cost s t*size v := by
  have ht := H.ht
  have hs := H.hs
  have hv := size_pos H.hv
  have hr : ‖s‖ ≤ 1/100 := by linarith [H.cut.1,H.small]
  have h1 : ‖x+(delta t j:ℂ)*c*y‖ ≤ 4*size v := by
    apply (norm_add_le ..).trans
    linarith [correction_le hc hy ht j,mul_le_mul_of_nonneg_right H.small hv.le]
  have h2 : ‖off b s‖ ≤ 6*‖s‖ := by
    rw [off,norm_mul,mul_comm (6:ℝ)]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg s)
    apply le_trans (norm_add_le ..)
    simp only [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hb,
      show ‖(2:ℂ)‖=2 by norm_num]
    linarith
  rw [show (base k s*x + delta t j*off a s*y) +
       (delta t j:ℂ)*c*(base l s*y+delta t j*off b s*x)
       -phase s k*(x+(delta t j:ℂ)*c*y) =
       (base k s-phase s k)*(x+(delta t j:ℂ)*c*y) +
       (delta t j:ℂ)*(s^2/2)*y + (delta t j:ℂ)^2*c*off b s*x by
        rw [eq];unfold base off; push_cast; ring]
  apply (norm_add_le ..).trans
  apply le_trans (add_le_add (norm_add_le ..) le_rfl)
  simp only [norm_mul,norm_div,norm_pow,Complex.norm_real,Real.norm_eq_abs,delta_abs ht,
    show ‖(2:ℂ)‖=2 by norm_num]
  have i := mul_le_mul (phase_bound hs hk ku hr) h1 (norm_nonneg _) (by positivity)
  have r := mul_le_mul (mul_le_mul_of_nonneg_right H.small (by positivity : 0 ≤ ‖s‖^2/2))
    hy (norm_nonneg _) (by positivity)
  have q := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hc (sq_nonneg t))
    h2 (norm_nonneg _) (by positivity)) hx (norm_nonneg _) (by positivity)
  unfold cost
  linarith only [i,r,q,mul_nonneg hs hv.le,mul_nonneg (sq_nonneg ‖s‖) hv.le,
    mul_nonneg (mul_nonneg (sq_nonneg t) (norm_nonneg s)) hv.le]

/-- Build a word by prepending constant runs. -/
inductive Blocks : ℕ → List Bool → Prop
| nil : Blocks 0 []
| add {N : ℕ} {l : List Bool} (j : Bool) (k : ℕ) (h : Blocks N l) :
    Blocks (N+1) (List.replicate k j ++ l)

lemma blocks_word (k : ℕ) (b : Bool) : Blocks 3 (word k b) := by
  simpa [word,List.append_assoc] using
    (Blocks.add b k (Blocks.add (!b) (2*k) (Blocks.add b k .nil)))

lemma extend_phase {a x y z : ℂ} {m n : ℕ} {r q : ℝ} (ha : ‖a‖=1)
    (f : ‖x-a^m*y‖ ≤ r) (g : ‖y-a^n*z‖ ≤ q) :
    ‖x-a^(m+n)*z‖ ≤ r+q := by
  rw [pow_add,mul_assoc,show x-a^m*(a^n*z)=x-a^m*y+a^m*(y-a^n*z) by ring]
  apply (norm_add_le ..).trans
  rw [norm_mul,norm_pow,ha,one_pow,one_mul]
  exact add_le_add f g

set_option maxHeartbeats 1400000 in
lemma block_track (H : Run s t m w v) (f g : Port → ℂ) (k l a b c : ℝ)
    (hk : 0 ≤ k) (ku : k ≤ 6) (hb : 0 ≤ b) (bu : b ≤ 5)
    (hc : |c| ≤ 2) (eq : a=c*(k-l))
    (fg : ∀ j z, f (act s t j z) = base k s*f z + delta t j*off a s*g z ∧
        g (act s t j z) = base l s*g z + delta t j*off b s*f z)
    (bound : ∀ {r : List Bool}, r <:+ w →
        ‖f (product t s r v)‖ ≤ 3*size v ∧ ‖g (product t s r v)‖ ≤ 3*size v)
    {N : ℕ} {u : List Bool} (blocks : Blocks N u) (sub : u <:+ w) :
    ‖f (product t s u v)-phase s k^u.length*f v‖ ≤
      u.length*(300*cost s t*size v) + N*(12*t*size v) := by
  induction blocks with
  | nil => simp [product]
  | @add N u j n h ih =>
    have su : u <:+ w := (List.suffix_append _ _).trans sub
    let a' := (delta t j:ℂ)*c
    let Z := fun z => f z+a'*g z
    have aux (i : ℕ) (q : List.replicate i j ++ u <:+ w) :
        ‖Z (product t s (List.replicate i j ++ u) v)-phase s k^i*Z (product t s u v)‖ ≤
          i*(300*cost s t*size v) := by
      induction i with
      | zero => simp
      | succ i hi =>
        rw [List.replicate_succ,List.cons_append] at q ⊢
        have sl := (List.suffix_cons _ _).trans q
        apply next_phase _ _ _ _ _ _ _ _ (hi sl)
        let y := product t s (List.replicate i j ++ u) v
        change ‖Z (act s t j y)-phase s k*Z y‖ ≤ _
        dsimp only [Z,a']
        rw [(fg j y).1,(fg j y).2]
        exact corrected_step H j k l a b c hk ku hb bu hc eq _ _ (bound sl).1 (bound sl).2
    have est : ‖f (product t s (List.replicate n j ++ u) v)-phase s k^n*f (product t s u v)‖ ≤
        n*(300*cost s t*size v)+12*t*size v := by
      let x := product t s (List.replicate n j ++ u) v
      let y := product t s u v
      rw [show f x-phase s k^n*f y = (Z x-phase s k^n*Z y) +
          (phase s k^n*(a'*g y)-a'*g x) by unfold Z;ring]
      apply (norm_add_le ..).trans
      apply add_le_add (aux n sub)
      apply (norm_sub_le ..).trans
      rw [norm_mul,norm_pow,phase_unit,one_pow,one_mul]
      exact (add_le_add (correction_le hc (bound su).2 H.ht j)
        (correction_le hc (bound sub).2 H.ht j)).trans (by linarith)
    rw [List.length_append,List.length_replicate]
    apply (extend_phase (phase_unit s k) est (ih su)).trans
    push_cast
    exact le_of_eq (by ring)

lemma tracking (H : Run s t m w v) {N : ℕ} {u : List Bool}
    (blocks : Blocks N u) (sub : u <:+ w) :
    ‖plus (product t s u v)-phase s 6^u.length*plus v‖ ≤
      u.length*(300*cost s t*size v) + N*(12*t*size v) ∧
    ‖minus (product t s u v)-phase s 2^u.length*minus v‖ ≤
      u.length*(300*cost s t*size v) + N*(12*t*size v) := by
  exact ⟨block_track H plus minus 6 2 1 5 (1/4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (channel s t)
    (fun r => H.radius r) blocks sub,
    block_track H minus plus 2 6 5 1 (-5/4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (fun j z => (channel s t j z).symm)
    (fun r => (H.radius r).symm) blocks sub⟩
end CyclicDualPhos.Q8.Edge
