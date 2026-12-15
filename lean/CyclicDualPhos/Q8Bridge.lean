module
public import CyclicDualPhos.Q8ThresholdData
/-! Equivalence of physical modes and nonzero local roots for both signed words. -/
@[expose] public section
noncomputable section
namespace CyclicDualPhos.Q8.Edge
open Complex Filter Topology

lemma F_zero (p h t q : ℂ) : F p h t q 0 = 0 := by
  have hr : ret p 0 = 0 := by simp [ret, slopeLog]
  have hp0 (g : ℂ) : part p 0 g = 1 := by simp [part, slopeLog]
  have ha : halfA p 0 (gap 0 t) = 1 := by simp [halfA, hp0]
  have hb : halfB p 0 (gap 0 t) = 0 := by simp [halfB, hp0]
  have he : evenPart 0 t 1 0 = 0 := by simp [evenPart]
  have ho : oddPart 1 0 = 0 := by simp [oddPart]
  simp [F, chart, fac, hr, ha, hb, he, ho]

private lemma delta_not (t : ℝ) (b : Bool) : delta t (!b) = -delta t b := by
  cases b <;> simp [delta]

private lemma word_run (s : ℂ) (t : ℝ) (b : Bool) (g : ℂ) (ng : g ≠ 0)
    (dg : discr s (delta t b) = g ^ 2) (k : ℕ) (v : Port) :
    product t s (word k b) v = fourPack s (delta t b)
      ((mult s g ^ k + mult s (-g) ^ k) / 2)
      ((mult s g ^ k - mult s (-g) ^ k) / (2 * g)) v := by
  have a := run s t b g ng dg k
  have dg' : discr s (delta t (!b)) = g ^ 2 := by
    simpa [delta_not, discr] using dg
  have c := run s t (!b) g ng dg' k
  have app (w u : List Bool) (x : Port) :
      product t s (w ++ u) x = product t s w (product t s u x) := by
    simp [product, List.foldr_append]
  unfold word
  rw [two_mul, List.replicate_add]
  simp only [app, a, c, fourPack, delta_not, Complex.ofReal_neg]

private lemma actual_chart_gen (k m : ℕ) (b : Bool) (p h q : ℂ) (t' : ℝ) (z : ℂ)
    (pk : (k : ℂ) * (4 * p) = 1) (hm : h = 4 * m * p)
    (pt : h * (delta t' b : ℂ) = q)
    (dg : discr (p * z) (delta t' b) ≠ 0)
    (a : mult (p * z) (gap (p * z) (delta t' b)) ≠ 0)
    (c1 : mult (p * z) (-gap (p * z) (delta t' b)) ≠ 0)
    (c2 : diagEntry (p * z) 1 ≠ 0) :
    F p h (delta t' b) q z =
      detTest (diagEntry (p * z) 1 ^ m)
        (product t' (p * z) (word k b) (1, 0))
        (product t' (p * z) (word k b) (0, 1)) := by
  let g := gap (p * z) (delta t' b)
  have f (x : ℂ) (hx : mult (p * z) x ≠ 0) :
      part p z x = mult (p * z) x ^ k := by
    rw [part, mult, mul_assoc p z]
    exact power_log pk (by simpa [mult, mul_assoc] using hx)
  have dd : diagEntry (p * z) 1 = 1 + p * (z * center (p * z)) := by
    unfold diagEntry center; ring
  have Y : Complex.exp (h * ret p z) = diagEntry (p * z) 1 ^ m := by
    rw [dd, ← Complex.exp_log (show 1 + p * (z * center (p * z)) ≠ 0 by rw [← dd]; exact c2),
      ← Complex.exp_nat_mul]
    congr 1
    rw [← lg_mul, hm]
    unfold ret slopeLog
    ring
  have pw : (Complex.exp (h * ret p z) - 1) * (delta t' b : ℂ) =
      q * ret p z * ex (h * ret p z) := by
    rw [← ex_mul, ← pt]
    ring
  rw [word_run _ _ _ _ (gap_ne _ _) (gap_sq dg).symm,
    word_run _ _ _ _ (gap_ne _ _) (gap_sq dg).symm,
    pack_test, ← Y, pw]
  unfold F chart fac
  dsimp only [halfA, halfB]
  rw [f _ a, f _ c1]
  ring

lemma bridge (k m : ℕ → ℕ) (t : ℕ → ℝ) (b : Bool) (hk : ∀ i, 0 < k i)
    (hp : Tendsto (fun i => 1 / (4 * (k i : ℝ))) atTop (𝓝 0))
    (ht : Tendsto t atTop (𝓝 0)) (g : ℕ → ℂ) (z : ℂ) (hg : Tendsto g atTop (𝓝 z)) :
    ∀ᶠ i in atTop,
      let p : ℝ := 1 / (4 * (k i : ℝ))
      let h : ℝ := 4 * (m i : ℝ) * p
      let a := delta (t i) b
      let u := direction b ((m i : ℝ) * t i)
      mode (m i) (word (k i) b) (t i) ((p : ℂ) * g i) ↔
        g i ≠ 0 ∧ F p h a (↑(u * p)) (g i) = 0 := by
  let p_seq : ℕ → ℝ := fun i => 1 / (4 * (k i : ℝ))
  let s_seq : ℕ → ℂ := fun i => (p_seq i : ℂ) * g i
  let d_seq : ℕ → ℂ := fun i => (delta (t i) b : ℂ)
  have hpc : Tendsto (fun i => (p_seq i : ℂ)) atTop (𝓝 0) := by
    simpa [p_seq, Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hp
  have hs : Tendsto s_seq atTop (𝓝 0) := by
    simpa [s_seq] using hpc.mul hg
  have hd_real : Tendsto (fun i => delta (t i) b) atTop (𝓝 0) := by
    cases b
    · simpa [delta] using ht.neg
    · simpa [delta] using ht
  have hd : Tendsto d_seq atTop (𝓝 0) := by
    simpa [d_seq, Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hd_real
  have hdiscr : Tendsto (fun i => discr (s_seq i) (d_seq i)) atTop (𝓝 4) := by
    unfold discr
    simpa using (tendsto_const_nhds (x := (4 : ℂ))).add
      ((hd.pow 2).mul ((((tendsto_const_nhds (x := (3 : ℂ))).add
        (hs.div_const 2)).pow 2).sub (tendsto_const_nhds (x := (4 : ℂ)))))
  have hgap : Tendsto (fun i => gap (s_seq i) (d_seq i)) atTop (𝓝 2) := by
    have dd : Tendsto (fun i => discr (s_seq i) (d_seq i) / 4) atTop (𝓝 1) := by
      simpa using hdiscr.div_const 4
    unfold gap
    simpa using (((dd.clog (by simp)).div_const 2).cexp.const_mul (2 : ℂ))
  have hcenter : Tendsto (fun i => center (s_seq i)) atTop (𝓝 4) := by
    simpa [center] using (hs.div_const 2).const_add (4 : ℂ)
  have hmult (q_seq : ℕ → ℂ) (v : ℂ) (hq : Tendsto q_seq atTop (𝓝 v)) :
      ∀ᶠ i in atTop, mult (s_seq i) (q_seq i) ≠ 0 :=
    ((hs.mul (hcenter.add hq)).const_add (1 : ℂ)).eventually_ne (by simp)
  have hdiag : ∀ᶠ i in atTop, diagEntry (s_seq i) 1 ≠ 0 := by
    have hm := ((hs.mul hcenter).const_add (1 : ℂ)).eventually_ne (by simp : (1 : ℂ) + 0 * 4 ≠ 0)
    filter_upwards [hm] with i hi
    rwa [show diagEntry (s_seq i) 1 = 1 + s_seq i * center (s_seq i) by
      unfold diagEntry center; ring]
  filter_upwards [hdiscr.eventually_ne (by norm_num : (4 : ℂ) ≠ 0),
    hmult _ _ hgap, hmult _ _ hgap.neg, hdiag] with i hdg ha hc1 hc2
  dsimp only
  have hnw : word (k i) b ≠ [] := by
    intro h0
    have hlen := congrArg List.length h0
    simp [word] at hlen
    exact (hk i).ne' (by omega)
  have hkc : (k i : ℂ) ≠ 0 := by exact_mod_cast (hk i).ne'
  have hp_pos : (0 : ℝ) < 1 / (4 * (k i : ℝ)) := by
    have hk_pos : (0 : ℝ) < k i := by exact_mod_cast hk i
    positivity
  have hp_ne : ((1 / (4 * (k i : ℝ)) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hp_pos.ne'
  have pk : (k i : ℂ) * (4 * ((1 / (4 * (k i : ℝ)) : ℝ) : ℂ)) = 1 := by
    push_cast
    field_simp [hkc]
  have hm_eq : ((4 * (m i : ℝ) * (1 / (4 * (k i : ℝ))) : ℝ) : ℂ) =
      4 * (m i : ℂ) * ((1 / (4 * (k i : ℝ)) : ℝ) : ℂ) := by
    push_cast
    ring
  have pt_eq : ((4 * (m i : ℝ) * (1 / (4 * (k i : ℝ))) : ℝ) : ℂ) * (delta (t i) b : ℂ) =
      ((direction b ((m i : ℝ) * t i) * (1 / (4 * (k i : ℝ))) : ℝ) : ℂ) := by
    push_cast
    cases b <;> simp [direction, delta] <;> ring
  have ident := actual_chart_gen (k i) (m i) b
    ((1 / (4 * (k i : ℝ)) : ℝ) : ℂ)
    ((4 * (m i : ℝ) * (1 / (4 * (k i : ℝ))) : ℝ) : ℂ)
    ((direction b ((m i : ℝ) * t i) * (1 / (4 * (k i : ℝ))) : ℝ) : ℂ)
    (t i) (g i) pk hm_eq pt_eq hdg ha hc1 hc2
  rw [dispersion hnw, ← ident, mul_ne_zero_iff_left hp_ne]

end CyclicDualPhos.Q8.Edge
