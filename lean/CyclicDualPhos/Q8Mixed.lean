module

public import CyclicDualPhos.Q8Scale
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

set_option linter.style.header false

@[expose] public section
noncomputable section
namespace CyclicDualPhos.Q8
open Set

lemma one_interval {a : ℝ} (ha : 0 < a) (f g : ℝ → ℝ)
    (d : ∀ x ∈ Icc 0 a, HasDerivAt f (g x) x) :
    ∃ u ∈ Icc 0 a, f a - f 0 = a*g u := by
  obtain ⟨x,hx,e⟩ := exists_hasDerivAt_eq_slope f g ha
    (fun y hy => (d y hy).continuousAt.continuousWithinAt)
    (fun y hy => d y (Ioo_subset_Icc_self hy))
  rw [sub_zero,eq_div_iff ha.ne'] at e
  exact ⟨x,Ioo_subset_Icc_self hx,by linarith⟩

/-- Real part and derivative data on a positive parameter box.
The difference in h is taken at t and at zero BEFORE the second MVT. -/
theorem box_split {p h t : ℝ} (hp : 0 < p) (hh : 0 < h) (ht : 0 < t)
    (f a : ℝ → ℝ → ℝ → ℝ) (g b : ℝ → ℝ → ℝ)
    (dp : ∀ x ∈ Icc 0 p, HasDerivAt (fun y => f y h t) (a x h t) x)
    (dh : ∀ y ∈ Icc 0 h, ∀ z ∈ Icc 0 t,
      HasDerivAt (fun w => f 0 w z) (g y z) y)
    (dt : ∀ y ∈ Icc 0 h, ∀ z ∈ Icc 0 t, HasDerivAt (g y) (b y z) z)
    (ax : f 0 h 0 = 0) (ay : f 0 0 t = 0) (o : f 0 0 0 = 0) :
    ∃ x ∈ Icc 0 p, ∃ y ∈ Icc 0 h, ∃ z ∈ Icc 0 t,
      f p h t = p*a x h t + h*t*b y z := by
  obtain ⟨x,hx,u⟩ := one_interval hp (fun y => f y h t) (fun y => a y h t) dp
  obtain ⟨y,hy,v⟩ := one_interval hh (fun w => f 0 w t - f 0 w 0)
    (fun w => g w t - g w 0) (fun y hy =>
      (dh y hy t ⟨ht.le,le_rfl⟩).sub (dh y hy 0 ⟨le_rfl,ht.le⟩))
  obtain ⟨z,hz,w⟩ := one_interval ht (g y) (b y) (dt y hy)
  refine ⟨x,hx,y,hy,z,hz,?_⟩
  rw [ax,ay,o,w] at v
  linarith

/-- Unproved local analytic input. The root at the integer parameters
must solve the physical dispersion relation, not just a limiting equation. -/
structure LocalRoot where
  Z : ℝ → ℝ → ℝ → ℂ
  A : ℝ → ℝ → ℝ → ℝ
  G : ℝ → ℝ → ℝ
  B : ℝ → ℝ → ℝ
  r : ℝ
  pos : 0 < r
  first : ∀ p ∈ Icc 0 r, ∀ h ∈ Icc 0 r, ∀ t ∈ Icc 0 r,
    HasDerivAt (fun u => (Z u h t).re) (A p h t) p
  second : ∀ h ∈ Icc 0 r, ∀ t ∈ Icc 0 r,
    HasDerivAt (fun u => (Z 0 u t).re) (G h t) h
  mixed : ∀ h ∈ Icc 0 r, ∀ t ∈ Icc 0 r, HasDerivAt (G h) (B h t) t
  axis1 : ∀ h ∈ Icc 0 r, (Z 0 h 0).re = 0
  axis2 : ∀ t ∈ Icc 0 r, (Z 0 0 t).re = 0
  jets : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ δ ≤ r ∧
    ∀ p ∈ Icc 0 δ, ∀ h ∈ Icc 0 δ, ∀ t ∈ Icc 0 δ,
      |A p h t-damp| < ε ∧ |B h t-drive| < ε
  actual : ∀ k m : ℕ, 0 < k → 0 < m →
    ∀ p h t : ℝ, p = 1/(4*k) → h = (4*m:ℝ)/(4*k) → t = 8/m →
    p ≤ r → h ≤ r → t ≤ r → D k m t (Z p h t/(4*k)) = 0

theorem branch_of_local (L : LocalRoot) : BranchControl := by
  intro ε he
  obtain ⟨δ,hd,ds,J⟩ := L.jets ε he
  obtain ⟨M,hM⟩ := exists_nat_gt (8/δ)
  refine ⟨δ/4,M,by positivity,?_⟩
  intro k m hk hm hmM ratio
  have pk : (0:ℝ) < k := by positivity
  have pm : (0:ℝ) < m := by positivity
  let p : ℝ := 1/(4*k)
  let h : ℝ := 4*m/(4*k)
  let t : ℝ := 8/m
  have hp : 0 < p := by unfold p; positivity
  have hh : 0 < h := by unfold h; positivity
  have ht : 0 < t := by unfold t; positivity
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have th : t ≤ δ := by
    apply (div_le_iff₀ pm).mpr
    have := (div_lt_iff₀ hd).mp (hM.trans_le (Nat.cast_le.mpr hmM))
    linarith
  have sh : h ≤ δ := by
    apply (div_le_iff₀ (by positivity : 0 < 4*(k:ℝ))).mpr
    linarith
  have ph : p ≤ δ := by
    apply le_trans _ sh
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have H : h ∈ Icc 0 δ := ⟨hh.le,sh⟩
  have T : t ∈ Icc 0 δ := ⟨ht.le,th⟩
  have ir : Icc 0 δ ⊆ Icc 0 L.r := Icc_subset_Icc_right ds
  obtain ⟨x,hx,y,hy,z,hz,e⟩ := box_split hp hh ht
    (fun p h t => (L.Z p h t).re) L.A L.G L.B
    (fun u hu => L.first u (ir (Icc_subset_Icc_right ph hu)) h (ir H) t (ir T))
    (fun u hu v hv => L.second u (ir (Icc_subset_Icc_right sh hu)) v
      (ir (Icc_subset_Icc_right th hv)))
    (fun u hu v hv => L.mixed u (ir (Icc_subset_Icc_right sh hu)) v
      (ir (Icc_subset_Icc_right th hv)))
    (L.axis1 h (ir H)) (L.axis2 t (ir T)) (L.axis1 0 ⟨le_rfl,L.pos.le⟩)
  refine ⟨L.Z p h t,L.A x h t,L.B y z,
    L.actual k m hk hm p h t rfl rfl rfl (ph.trans ds) (sh.trans ds) (th.trans ds),
    ?_,(J x (Icc_subset_Icc_right ph hx) h H t T).1,
    (J x (Icc_subset_Icc_right ph hx) y (Icc_subset_Icc_right sh hy) z
      (Icc_subset_Icc_right th hz)).2⟩
  rw [e]
  unfold p h t
  ring
end CyclicDualPhos.Q8
