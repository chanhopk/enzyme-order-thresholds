module
public import CyclicDualPhos.Q8Implicit
public import CyclicDualPhos.Q8Protect
@[expose] public section
noncomputable section
namespace CyclicDualPhos.Q8
open Complex Filter Topology

lemma root_accuracy {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ u : RPar in 𝓝 0, 0 < u.1 →
      |(root (args u)).re / u.1 - gain| < ε := by
  have l := (hasStrictFDerivAt_iff_isLittleO.mp strict_root).bound (half_pos he)
  filter_upwards [(ta.prodMk_nhds tb).eventually l,pure_axis] with u hu ha
  intro hp
  have k : args u-axis u = (u.1:ℂ) • ((1,0,0):Params) := by
    ext <;> simp [args,axis]
  change ‖root (args u) - root (axis u) - rootDiff (args u-axis u)‖ ≤
      ε/2 * ‖args u-axis u‖ at hu
  rw [k,map_smul,root_dir,smul_eq_mul,norm_smul] at hu
  have n : ‖((1,0,0):Params)‖ = 1 := by simp [Prod.norm_def]
  rw [n,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp] at hu
  have h := (Complex.abs_re_le_norm _).trans hu
  rw [Complex.sub_re,Complex.sub_re,ha,← Complex.ofReal_mul,Complex.ofReal_re] at h
  rw [div_sub' hp.ne',abs_div,abs_of_pos hp,div_lt_iff₀ hp]
  rw [sub_zero] at h
  linarith [mul_pos he hp]

def valid (s t : ℂ) : Prop :=
  discr s t ≠ 0 ∧ mult s (gap s t) ≠ 0 ∧ mult s (-gap s t) ≠ 0 ∧ diagEntry s 1 ≠ 0

lemma valid_near : ∀ᶠ u : RPar in 𝓝 0,
    valid (u.1*root (args u)) u.2.2 := by
  let f := fun u : RPar => (u.1:ℂ)*root (args u)
  let g := fun u : RPar => (u.2.2:ℂ)
  have a : Tendsto f (𝓝 0) (𝓝 0) := by
    have p : Tendsto (fun u : RPar => (u.1:ℂ)) (𝓝 0) (𝓝 0) := by
      simpa using! (show Continuous (fun u : RPar => (u.1:ℂ)) by fun_prop).continuousAt
        (x:=(0:RPar)) |>.tendsto
    simpa [f,Function.comp_def] using p.mul (root_lim.comp ta)
  have b : Tendsto g (𝓝 0) (𝓝 0) := by
    simpa [g] using! (show Continuous g by unfold g; fun_prop).continuousAt
      (x:=(0:RPar)) |>.tendsto
  have d : Tendsto (fun u => discr (f u) (g u)) (𝓝 0) (𝓝 4) := by
    unfold discr
    simpa using (tendsto_const_nhds (x:=(4:ℂ))).add
      ((b.pow 2).mul ((((tendsto_const_nhds (x:=(3:ℂ))).add
        (a.div_const 2)).pow 2).sub (tendsto_const_nhds (x:=(4:ℂ)))))
  have r : Tendsto (fun u => gap (f u) (g u)) (𝓝 0) (𝓝 2) := by
    have dd : Tendsto (fun u => discr (f u) (g u)/4) (𝓝 0) (𝓝 1) := by
      simpa using d.div_const 4
    unfold gap
    simpa using (((dd.clog (by simp)).div_const 2).cexp.const_mul (2:ℂ))
  have c : Tendsto (fun u => center (f u)) (𝓝 0) (𝓝 4) := by
    simpa [center] using (a.div_const 2).const_add (4:ℂ)
  have j (q : RPar → ℂ) (v : ℂ) (hq : Tendsto q (𝓝 0) (𝓝 v)) :
      ∀ᶠ u in 𝓝 0, mult (f u) (q u) ≠ 0 := by
    exact ((a.mul (c.add hq)).const_add (1:ℂ)).eventually_ne (by simp)
  have m := ((a.mul c).const_add (1:ℂ)).eventually_ne (by simp : (1:ℂ)+0*4 ≠ 0)
  filter_upwards [d.eventually_ne (by norm_num : (4:ℂ) ≠ 0),j _ _ r,j _ _ r.neg,m] with u h i k l
  refine ⟨h,i,k,?_⟩
  change diagEntry (f u) 1 ≠ 0
  rw [show diagEntry (f u) 1 = 1+f u*center (f u) by unfold diagEntry center; ring]
  exact l

theorem physical_branch : BranchControl := by
  intro ε he
  obtain ⟨δ,hd,hgood⟩ := Metric.eventually_nhds_iff.mp
    ((root_accuracy he).and (valid_near.and (ta.eventually root_sol)))
  obtain ⟨M,hM⟩ := exists_nat_gt (8/δ)
  refine ⟨δ/4,M,by positivity,?_⟩
  intro k m hk hm hmM ratio
  have pk : (0:ℝ) < k := by positivity
  have pm : (0:ℝ) < m := by positivity
  let p : ℝ := 1/(4*k)
  let h : ℝ := 4*m/(4*k)
  let t : ℝ := 8/m
  let u : RPar := (p,h,t)
  have hp : 0 < p := by unfold p; positivity
  have hh : 0 < h := by unfold h; positivity
  have ht : 0 < t := by unfold t; positivity
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have th : t < δ := by
    apply (div_lt_iff₀ pm).mpr
    have := (div_lt_iff₀ hd).mp (hM.trans_le (Nat.cast_le.mpr hmM))
    linarith
  have sh : h < δ := by
    apply (div_lt_iff₀ (by positivity : 0 < 4*(k:ℝ))).mpr
    linarith
  have ph : p < δ := by
    apply lt_of_le_of_lt _ sh
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have close : dist u 0 < δ := by
    rw [dist_zero_right]
    simp [u,Prod.norm_def,Real.norm_eq_abs,abs_of_pos hp,abs_of_pos hh,abs_of_pos ht,ph,sh,th]
  obtain ⟨acc,⟨d,a,b,c⟩,sol⟩ := hgood close
  let z := root (args u)
  have kc : (k:ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have mc : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have ident := actual_chart k m (p:ℂ) h t t z
    (by unfold p; push_cast; field_simp) (by unfold h p; push_cast; ring)
    rfl (by unfold h t p; push_cast; field_simp; norm_num) d a b c
  change chart p h t z = 0 at sol
  rw [ident,show (p:ℂ)*z=z/(4*k) by unfold p; push_cast; ring] at sol
  refine ⟨z,z.re/p-32*drive,drive,sol,?_,?_,by simpa using he⟩
  · unfold p; field_simp; ring
  · rw [show z.re/p-32*drive-damp = z.re/p-gain by unfold gain; ring]
    exact acc hp

theorem return_scale :
    ∃ c C η : ℝ, ∃ M : ℕ, 0 < c ∧ 0 < C ∧ 0 < η ∧
    ∀ n m : ℕ, 0 < n → 4 ∣ n → 0 < m → M ≤ m → (m:ℝ) < η*n →
      (contrasts n m).Nonempty ∧
      c/m ≤ sInf (contrasts n m) ∧ sInf (contrasts n m) ≤ C/m :=
  scale_of_estimates protected_order alternating physical_branch
end CyclicDualPhos.Q8
