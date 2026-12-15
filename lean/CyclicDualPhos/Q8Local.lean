module
public import CyclicDualPhos.Q8ThresholdData
/-! Uniform real-part displacement from the imaginary axis by strict differentiation. -/
@[expose] public section
noncomputable section
namespace CyclicDualPhos.Q8.Edge
open Complex Filter Topology
open scoped ComplexConjugate

abbrev Ang := ℂ × ℂ × ℂ × ℂ
def eq4 (v : Ang × ℂ) := F v.1.1 v.1.2.1 v.1.2.2.1 v.1.2.2.2 v.2

lemma local_branch (z : ℂ) (hz : z.re = 0) (hn : dz z ≠ 0) (hc : eq4 (0,z) = 0)
    (df4 : (Ang × ℂ) →L[ℂ] ℂ) (hs : HasStrictFDerivAt eq4 df4 (0,z))
    (fz : df4 (0,1) = dz z) (fp : df4 ((1,0,0,0),0) = dp z) (fq : df4 ((0,0,0,1),0) = z * odd z)
    (p h t u : ℕ → ℝ) (L : ℝ)
    (hp : Tendsto p atTop (𝓝 0)) (hh : Tendsto h atTop (𝓝 0)) (ht : Tendsto t atTop (𝓝 0))
    (hu : Tendsto u atTop (𝓝 L)) (pp : ∀ᶠ i in atTop, 0 < p i) :
    ∃ f : ℕ → ℂ, Tendsto f atTop (𝓝 z) ∧
      (∀ᶠ i in atTop, F (p i) (h i) (t i) (↑(u i * p i)) (f i) = 0) ∧
      Tendsto (fun i => (f i).re / p i) atTop (𝓝 (shift z L)) ∧
      ∀ g : ℕ → ℂ, Tendsto g atTop (𝓝 z) →
        (∀ᶠ i in atTop, F (p i) (h i) (t i) (↑(u i * p i)) (g i) = 0) →
        ∀ᶠ i in atTop, f i = g i := by
  let vert : ℂ →L[ℂ] ℂ := df4.comp (ContinuousLinearMap.inr ℂ Ang ℂ)
  let undo : ℂ →L[ℂ] ℂ := (dz z)⁻¹ • ContinuousLinearMap.id ℂ ℂ
  have vert_apply (w : ℂ) : vert w = w * dz z := by
    change df4 (0, w) = _
    rw [show ((0, w) : Ang × ℂ) = w • ((0, 1) : Ang × ℂ) by simp,
      map_smul, fz, smul_eq_mul]
  have undo_apply (w : ℂ) : undo w = (dz z)⁻¹ * w := rfl
  have hl : vert.comp undo = ContinuousLinearMap.id ℂ ℂ := by
    apply ContinuousLinearMap.ext
    intro w
    change vert (undo w) = w
    rw [vert_apply, undo_apply]
    field_simp [hn]
  have hr : undo.comp vert = ContinuousLinearMap.id ℂ ℂ := by
    apply ContinuousLinearMap.ext
    intro w
    change undo (vert w) = w
    rw [undo_apply, vert_apply]
    field_simp [hn]
  have hinv : vert.IsInvertible := .of_inverse hl hr
  have hinv_eq : vert.inverse = undo := ContinuousLinearMap.inverse_eq hl hr
  let root : Ang → ℂ := hs.implicitFunctionOfProdDomain hinv
  let rootDiff : Ang →L[ℂ] ℂ := -(vert.inverse.comp (df4.comp (ContinuousLinearMap.inl ℂ Ang ℂ)))
  have strict_root : HasStrictFDerivAt root rootDiff 0 :=
    hs.hasStrictFDerivAt_implicitFunctionOfProdDomain hinv
  have root_lim : Tendsto root (𝓝 0) (𝓝 z) :=
    hs.tendsto_implicitFunctionOfProdDomain hinv
  have root_sol : ∀ᶠ x in 𝓝 (0 : Ang), eq4 (x, root x) = 0 := by
    have h1 : ∀ᶠ x in 𝓝 (0 : Ang), eq4 (x, root x) = eq4 (0, z) :=
      hs.eventually_apply_implicitFunctionOfProdDomain hinv
    simpa only [hc] using h1
  have uniq : ∀ᶠ v in 𝓝 ((0 : Ang), z), eq4 v = 0 ↔ root v.1 = v.2 := by
    have h1 := hs.eventually_apply_eq_iff_implicitFunctionOfProdDomain hinv
    simpa only [hc] using h1
  have rd_p : rootDiff (1, 0, 0, 0) = -dp z / dz z := by
    change -(vert.inverse (df4 ((1, 0, 0, 0), 0))) = _
    rw [hinv_eq, undo_apply, fp]
    ring
  have rd_q : rootDiff (0, 0, 0, 1) = -(z * odd z) / dz z := by
    change -(vert.inverse (df4 ((0, 0, 0, 1), 0))) = _
    rw [hinv_eq, undo_apply, fq]
    ring
  have rd_dir (c : ℂ) : rootDiff (1, 0, 0, c) = -(dp z + c * z * odd z) / dz z := by
    rw [show ((1, 0, 0, c) : Ang) = (1, 0, 0, 0) + c • (0, 0, 0, 1) by ext <;> simp,
      map_add, map_smul, rd_p, rd_q, smul_eq_mul]
    ring
  let args (i : ℕ) : Ang := ((p i : ℂ), (h i : ℂ), (t i : ℂ), ((u i * p i : ℝ) : ℂ))
  let axis (i : ℕ) : Ang := (0, (h i : ℂ), (t i : ℂ), 0)
  have hpc : Tendsto (fun i => (p i : ℂ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hp
  have hhc : Tendsto (fun i => (h i : ℂ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hh
  have htc : Tendsto (fun i => (t i : ℂ)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp ht
  have hupc : Tendsto (fun i => ((u i * p i : ℝ) : ℂ)) atTop (𝓝 0) := by
    have hup : Tendsto (fun i => u i * p i) atTop (𝓝 0) := by
      simpa using hu.mul hp
    simpa [Function.comp_def] using Complex.continuous_ofReal.continuousAt.tendsto.comp hup
  have ta : Tendsto args atTop (𝓝 0) :=
    hpc.prodMk_nhds (hhc.prodMk_nhds (htc.prodMk_nhds hupc))
  have tb : Tendsto axis atTop (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds (hhc.prodMk_nhds (htc.prodMk_nhds tendsto_const_nhds))
  have pure_axis : ∀ᶠ i in atTop, (root (axis i)).re = 0 := by
    have hconj_z : -conj z = z := by
      apply Complex.ext
      · simp [hz]
      · simp
    have hc_conj : Tendsto (fun w : ℂ => -conj w) (𝓝 z) (𝓝 z) := by
      have c : Continuous (fun w : ℂ => -conj w) := by fun_prop
      simpa [hconj_z] using c.continuousAt (x := z) |>.tendsto
    have l_conj : Tendsto (fun i => (axis i, -conj (root (axis i)))) atTop (𝓝 ((0 : Ang), z)) :=
      tb.prodMk_nhds (hc_conj.comp (root_lim.comp tb))
    filter_upwards [l_conj.eventually uniq, tb.eventually root_sol] with i hi ha
    simp only [eq4, axis, F, sub_zero, mul_zero, zero_mul, add_zero] at ha
    have hrefl := reflection (h i) (t i) (root (axis i)) ha
    have heq4 : eq4 (axis i, -conj (root (axis i))) = 0 := by
      simpa only [eq4, axis, F, sub_zero, mul_zero, zero_mul, add_zero] using hrefl
    have e : root (axis i) = -conj (root (axis i)) := hi.mp heq4
    have r := congrArg Complex.re e
    rw [Complex.neg_re, Complex.conj_re] at r
    linarith
  let f : ℕ → ℂ := fun i => root (args i)
  refine ⟨f, root_lim.comp ta, ta.eventually root_sol, ?_, ?_⟩
  · let dir (i : ℕ) : Ang := (1, 0, 0, (u i : ℂ))
    let dirL : Ang := (1, 0, 0, (L : ℂ))
    have huc : Tendsto (fun i => (u i : ℂ)) atTop (𝓝 (L : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp hu
    have hdir : Tendsto dir atTop (𝓝 dirL) :=
      tendsto_const_nhds.prodMk_nhds
        (tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds huc))
    have hrd : Tendsto (fun i => rootDiff (dir i)) atTop (𝓝 (rootDiff dirL)) :=
      rootDiff.continuous.continuousAt.tendsto.comp hdir
    have hq_err : Tendsto (fun i => (root (args i) - root (axis i)) / (p i : ℂ) - rootDiff (dir i))
        atTop (𝓝 0) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      let C : ℝ := ‖dirL‖ + 1
      have hC : 0 < C := by positivity
      have hδ : 0 < ε / (2 * C) := by positivity
      have l := (hasStrictFDerivAt_iff_isLittleO.mp strict_root).bound hδ
      have hdir_bound : ∀ᶠ i in atTop, ‖dir i‖ < C :=
        hdir.norm.eventually (gt_mem_nhds (lt_add_one ‖dirL‖))
      filter_upwards [(ta.prodMk_nhds tb).eventually l, pp, hdir_bound] with i hi hp_pos hnd
      have hdiff : args i - axis i = (p i : ℂ) • dir i := by
        ext <;> simp [args, axis, dir]
        ring
      have hnorm_diff : ‖args i - axis i‖ = p i * ‖dir i‖ := by
        rw [hdiff, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp_pos]
      have hp_ne : (p i : ℂ) ≠ 0 := by exact_mod_cast hp_pos.ne'
      have hrew : (root (args i) - root (axis i)) / (p i : ℂ) - rootDiff (dir i) =
          (root (args i) - root (axis i) - rootDiff (args i - axis i)) / (p i : ℂ) := by
        rw [hdiff, map_smul, smul_eq_mul]
        field_simp [hp_ne]
      rw [dist_zero_right, hrew, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp_pos]
      change ‖root (args i) - root (axis i) - rootDiff (args i - axis i)‖ ≤
        ε / (2 * C) * ‖args i - axis i‖ at hi
      have h1 : ‖root (args i) - root (axis i) - rootDiff (args i - axis i)‖ ≤ ε / 2 * p i := by
        calc ‖root (args i) - root (axis i) - rootDiff (args i - axis i)‖
            ≤ ε / (2 * C) * ‖args i - axis i‖ := hi
          _ = ε / (2 * C) * (p i * ‖dir i‖) := by rw [hnorm_diff]
          _ ≤ ε / (2 * C) * (p i * C) := by
            gcongr
          _ = ε / 2 * p i := by
            field_simp [hC.ne']
      calc ‖root (args i) - root (axis i) - rootDiff (args i - axis i)‖ / p i
          ≤ (ε / 2 * p i) / p i := by gcongr
        _ = ε / 2 := by field_simp [hp_pos.ne']
        _ < ε := half_lt_self hε
    have hq_lim : Tendsto (fun i => (root (args i) - root (axis i)) / (p i : ℂ))
        atTop (𝓝 (rootDiff dirL)) := by
      simpa using hq_err.add hrd
    have hre_lim : Tendsto (fun i => ((root (args i) - root (axis i)) / (p i : ℂ)).re)
        atTop (𝓝 (shift z L)) := by
      have hshift : (rootDiff dirL).re = shift z L := by
        dsimp only [dirL]
        rw [rd_dir]
        rfl
      simpa only [hshift, Function.comp_def] using
        Complex.continuous_re.continuousAt.tendsto.comp hq_lim
    refine hre_lim.congr' ?_
    filter_upwards [pure_axis] with i ha
    simp only [f, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, Complex.sub_re, ha]
  · intro g hg hg_sol
    have lg : Tendsto (fun i => (args i, g i)) atTop (𝓝 ((0 : Ang), z)) :=
      ta.prodMk_nhds hg
    filter_upwards [lg.eventually uniq, hg_sol] with i hi hgi
    exact hi.mp hgi

end CyclicDualPhos.Q8.Edge
