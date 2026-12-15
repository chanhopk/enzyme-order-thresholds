module
public import CyclicDualPhos.Q8RunTrack
/-! Uniform bound on the scaled frequency at a possible subcritical failure. -/
@[expose] public section
noncomputable section
namespace CyclicDualPhos.Q8.Edge

variable {s : ℂ} {t : ℝ} {m : ℕ} {w : List Bool} {v : Port}

def LocalGain (s : ℂ) (t : ℝ) := ∀ (v : Port) (j : Bool),
    energy v - 2 * delta t j * dotC (plus v) (minus v) + (s.re + ‖s‖^2)*energy v ≤
    energy (act s t j v) - 2 * delta t j * dotC (plus (act s t j v)) (minus (act s t j v))

def gauge (d : ℝ) (z : Port) := energy z - 2*d*dotC (plus z) (minus z)

lemma segment (H : Run s t m w v) (gain : LocalGain s t)
    (j : Bool) (n : ℕ) (l : List Bool) (sub : List.replicate n j ++ l <:+ w) :
    gauge (delta t j) (product t s l v) + n * (s.re+‖s‖^2)*energy v/5 ≤
      gauge (delta t j) (product t s (List.replicate n j ++ l) v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append] at sub ⊢
    have su := (List.suffix_cons _ _).trans sub
    have g := gain (product t s (List.replicate n j ++ l) v) j
    have he := mul_le_mul_of_nonneg_left (H.window su).1 (add_nonneg H.hs (sq_nonneg ‖s‖))
    have a := ih su
    rw [Nat.cast_succ]
    change _ ≤ gauge (delta t j) (act s t j (product t s (List.replicate n j ++ l) v))
    unfold gauge at *
    linarith only [a,g,he]

lemma block_estimate (H : Run s t m w v) (gain : LocalGain s t)
    (full : Blocks 3 w) (K : ℝ)
    (mixbound : ∀ {l : List Bool} {N : ℕ}, Blocks N l → N ≤ 3 → l <:+ w →
       mix (product t s l v) ≤ K * energy v) :
    (w.length:ℝ)*(s.re+‖s‖^2) ≤ 60*t*K := by
  have shiftbound {l : List Bool} {N : ℕ} (h : Blocks N l) (hn : N ≤ 3) (sl : l <:+ w)
      (j : Bool) :
      |2 * delta t j * dotC (plus (product t s l v)) (minus (product t s l v))| ≤
      2*t*(K*energy v) := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),delta_abs H.ht]
    exact mul_le_mul_of_nonneg_left ((dot_bound ..).trans (mixbound h hn sl))
      (mul_nonneg (by norm_num) H.ht)
  have aux {N : ℕ} {l : List Bool} (h : Blocks N l) (hn : N ≤ 3) (sl : l <:+ w) :
      energy v + l.length * (s.re+‖s‖^2)*energy v/5 ≤
        energy (product t s l v) + N*(4*t*(K*energy v)) := by
    induction h with
    | nil => simp [product]
    | @add N l j n h ih =>
      have s' := (List.suffix_append _ _).trans sl
      have a := ih (by omega) s'
      have b := (abs_le.mp (shiftbound (.add j n h) hn sl j)).1
      have c := (abs_le.mp (shiftbound h (by omega) s' j)).2
      have d := segment H gain j n l sl
      unfold gauge at d
      rw [List.length_append,List.length_replicate,Nat.cast_add,Nat.cast_succ]
      linarith only [a,b,c,d]
  have z := aux full le_rfl (List.suffix_refl w)
  norm_num at z
  apply le_of_mul_le_mul_right _ (epos H.hv)
  linarith only [z,terminal_energy H.hs H.close]

lemma crude (H : Run s t m w v) (h : (m:ℝ)*t ≤ 2) :
    (w.length:ℝ)*‖s‖ ≤ 5000*m := by
  obtain ⟨d,hd,hr,he⟩ := H.tail
  have du : ‖d‖ ≤ 60 := by
    linarith [mul_le_mul_of_nonneg_left H.cut.1 (Nat.cast_nonneg (α:=ℝ) m)]
  have g := grow H.hs H.ht H.small w v
  rw [he] at g
  have ev := epos H.hv
  apply le_of_mul_le_mul_right _ (mul_pos (norm_pos_iff.mpr H.ne) ev)
  linarith only [tail_weight d hr v,g,mul_le_mul_of_nonneg_left (mix_le v) (norm_nonneg d),
    mul_le_mul_of_nonneg_right hd ev.le,
    mul_le_mul_of_nonneg_right (show ‖d‖^2 ≤ 60*‖d‖ by nlinarith [norm_nonneg d]) ev.le,
    mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (norm_nonneg s)) ev.le]

lemma crudecost (H : Run s t m w v) (gain : LocalGain s t) (full : Blocks 3 w)
    (h : (m:ℝ)*t ≤ 2) : w.length*cost s t ≤ 11000*t := by
  have a := block_estimate H gain full 5 (fun {l} {_} _ _ sl => by
    linarith [(H.window sl).2, mix_le (product t s l v), epos H.hv])
  have b := mul_le_mul_of_nonneg_right (crude H h) (sq_nonneg t)
  unfold cost
  linarith only [a,b,mul_le_mul_of_nonneg_right h H.ht,H.ht]

set_option maxHeartbeats 1600000 in
lemma mix_bound (H : Run s t m w v) (gain : LocalGain s t) (full : Blocks 3 w)
    (h : (m:ℝ)*t ≤ 2) {l : List Bool} {N : ℕ} (blk : Blocks N l)
    (hn : N ≤ 3) (sub : l <:+ w) :
    mix (product t s l v) ≤ 40000000*(t+m*‖s‖)*energy v := by
  obtain ⟨d,hd,_,he⟩ := H.tail
  obtain ⟨a,b⟩ := tracking H full (List.suffix_refl w)
  have q := mul_le_mul hd (norms v).2.2 (norm_nonneg _) (by positivity)
  have bnd : ‖d*v.2‖ ≤ 5*m*‖s‖*size v := by rw [norm_mul]; exact q
  let R := 4000000*(t+m*‖s‖)*size v
  have ht := H.ht
  have vp := size_pos H.hv
  have mr : 0 ≤ (m:ℝ)*‖s‖*size v := by positivity
  have ll : (l.length:ℝ) ≤ w.length := by exact_mod_cast sub.length_le
  have co := mul_le_mul_of_nonneg_right (crudecost H gain full h) vp.le
  have tv := mul_nonneg ht vp.le
  have le : 0 ≤ cost s t := by unfold cost; have := H.hs; positivity
  have lb : (l.length:ℝ)*(300*cost s t*size v)+N*(12*t*size v) ≤ R := by
    unfold R
    have hl : (N:ℝ) ≤ 3 := by exact_mod_cast hn
    linarith only [co,tv,mr,mul_le_mul_of_nonneg_right ll (mul_nonneg le vp.le),
      mul_le_mul_of_nonneg_right hl tv]
  norm_num at a b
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
  obtain ⟨aa,bb⟩ := tracking H blk sub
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
  linarith [show 0 ≤ (t+m*‖s‖)*size v^2 by positivity]

set_option maxHeartbeats 1200000 in
lemma cutoff (H : Run s t m w v) (gain : LocalGain s t) (full : Blocks 3 w)
    (h : (m:ℝ)*t ≤ 2) : (w.length:ℝ)*‖s‖ ≤ 30000000000 := by
  have ev := epos H.hv
  have nr := norm_pos_iff.mpr H.ne
  have ht := H.ht
  have mr : 0 ≤ (m:ℝ)*‖s‖ := by positivity
  rcases le_total t ((m:ℝ)*‖s‖) with ha|ha
  · have z := block_estimate H gain full _ (fun a b c => mix_bound H gain full h a b c)
    apply le_of_mul_le_mul_right _ nr
    linarith only [z,mul_le_mul_of_nonneg_left ha ht, mul_le_mul_of_nonneg_right h nr.le,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) w.length) H.hs,nr]
  · obtain ⟨d,hd,hr,he⟩ := H.tail
    have g := grow H.hs H.ht H.small w v
    rw [he] at g
    have mi : mix v ≤ 80000000*t*energy v := by
      have f := mix_bound H gain full h Blocks.nil (by norm_num) List.nil_suffix
      simp only [product,List.foldr_nil] at f
      linarith only [f,mul_le_mul_of_nonneg_right ha ev.le]
    have q : ‖d‖^2 ≤ 25*m*‖s‖*t := by
      nlinarith only [mul_le_mul hd (show ‖d‖ ≤ 5*t by linarith) (norm_nonneg d)
        (show 0 ≤ 5*(m:ℝ)*‖s‖ by positivity)]
    have j := mul_le_mul hd mi (show 0 ≤ mix v by unfold mix;positivity)
        (show 0 ≤ 5*(m:ℝ)*‖s‖ by positivity)
    apply le_of_mul_le_mul_right _ (mul_pos nr ev)
    linarith only [g,tail_weight d hr v,j,mul_le_mul_of_nonneg_right q ev.le,
      mul_le_mul_of_nonneg_right h (mul_pos nr ev).le,mul_pos nr ev]
end CyclicDualPhos.Q8.Edge
