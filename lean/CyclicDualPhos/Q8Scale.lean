module

public import CyclicDualPhos.Q8Transfer
public import Mathlib.Analysis.Real.Pi.Bounds

set_option linter.style.header false

@[expose] public section
noncomputable section
namespace CyclicDualPhos.Q8

def alt : ℕ → List Bool
  | 0 => []
  | k+1 => true :: false :: true :: false :: alt k

def outside (k : ℕ) : List Bool :=
  List.replicate k true ++ List.replicate (2*k) false ++ List.replicate k true

theorem inventory (k : ℕ) :
    (alt k).length = 4*k ∧ (alt k).count true = (alt k).count false ∧
    (alt k).Perm (outside k) := by
  have H : (alt k).length = 4*k ∧ (alt k).count true = 2*k ∧
      (alt k).count false = 2*k := by
    induction k with
    | zero => simp [alt]
    | succ k ih =>
      simp [alt, List.count_cons, ih.1, ih.2.1, ih.2.2]
      all_goals omega
  refine ⟨H.1,H.2.1.trans H.2.2.symm,List.perm_iff_count.mpr ?_⟩
  intro b
  cases b <;> simp [outside,List.count_replicate,H.2.1,H.2.2] <;> omega

def D (k m : ℕ) (t : ℝ) (s : ℂ) :=
  detTest (diagEntry s 1 ^ m) (product t s (outside k) (1,0))
    (product t s (outside k) (0,1))

def damp : ℝ := -(Real.pi / 3)^2 * 35/12
def drive : ℝ := (Real.pi / 3)^2 * Real.sqrt 3/ (4*Real.pi)

theorem coefficient_positive : 0 < damp + 32*drive := by
  have hp := Real.pi_pos
  have hu := Real.pi_lt_four
  have hs : (5:ℝ)/3 < Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  have h : 0 < 96*Real.sqrt 3 - 35*Real.pi := by linarith
  unfold damp drive
  field_simp
  nlinarith [mul_pos hp h]

/-- The two-variable error terms after separating the zero-axis factors.
No assertion of existence is hidden in the coefficient computations. -/
def BranchControl : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, ∃ M : ℕ, 0 < η ∧
    ∀ k m : ℕ, 0 < k → 0 < m → M ≤ m → (m:ℝ) < η*(4*k) →
    ∃ z : ℂ, ∃ A B : ℝ, D k m (8/m) (z/(4*k)) = 0 ∧
      z.re = A/(4*k) + ((4*m:ℝ)/(4*k))*(8/m)*B ∧
      |A-damp| < ε ∧ |B-drive| < ε

theorem scale_of_estimates
    (protect : ∃ c : ℝ, 0 < c ∧ ∀ (m : ℕ) (w : List Bool) (t : ℝ),
      w ≠ [] → 0 ≤ t → t < 1 → (1+(m:ℝ))*t < c → stable m w t)
    (alternates : ∃ N : ℕ, ∀ k m : ℕ, 0 < k → N ≤ m → stable m (alt k) (8/m))
    (branch : BranchControl) :
    ∃ c C η : ℝ, ∃ M : ℕ, 0 < c ∧ 0 < C ∧ 0 < η ∧
    ∀ n m : ℕ, 0 < n → 4 ∣ n → 0 < m → M ≤ m → (m:ℝ) < η*n →
      (contrasts n m).Nonempty ∧
      c/m ≤ sInf (contrasts n m) ∧ sInf (contrasts n m) ≤ C/m := by
  obtain ⟨c,hc,prot⟩ := protect
  obtain ⟨N,halt⟩ := alternates
  obtain ⟨η,M,hη,H⟩ := branch ((damp+32*drive)/66) (by
    exact div_pos coefficient_positive (by norm_num))
  refine ⟨c/2,8,η,M+N+9,by positivity,by norm_num,hη,?_⟩
  rintro n m hn ⟨k,rfl⟩ hm hM hmn
  have hk : 0 < k := by omega
  push_cast at hmn
  obtain ⟨z,A,B,hd,hz,hA,hB⟩ := H k m hk hm (by omega) hmn
  have hs : 0 < A+32*B := by
    linarith [coefficient_positive,(abs_lt.mp hA).1,(abs_lt.mp hB).1]
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  have hq : 0 < (k:ℝ) := by exact_mod_cast hk
  have hr : 0 < z.re := by
    rw [hz, show A/(4*k)+((4*m:ℝ)/(4*k))*(8/m)*B = (A+32*B)/(4*k) by
      field_simp; ring]
    positivity
  have hroot : 0 < (z/(4*k)).re := by
    rw [show (4*(k:ℂ)) = ((4*(k:ℝ):ℝ):ℂ) by push_cast; rfl,
      Complex.div_ofReal_re]
    positivity
  have hv : (8:ℝ)/m ∈ contrasts (4*k) m := by
    have h8 : (8:ℝ) < m := by exact_mod_cast (show 8 < m by omega)
    have out : outside k ≠ [] := by
      intro ho
      have hh := (inventory k).2.2.length_eq
      rw [ho,(inventory k).1] at hh
      simp at hh
      omega
    refine ⟨by positivity,(div_lt_one hp).mpr h8,alt k,outside k,
      (inventory k).1,(inventory k).2.1,(inventory k).2.2,
      halt k m hk (by omega),_,(dispersion out).mpr ⟨?_,hd⟩,hroot⟩
    exact fun he => by rw [he] at hroot; simp at hroot
  have ne : (contrasts (4*k) m).Nonempty := ⟨_,hv⟩
  refine ⟨ne,le_csInf ne ?_,csInf_le ⟨0,fun x hx => hx.1.le⟩ hv⟩
  rintro t ⟨ht,ht',w,u,hw,_,perm,_,s,hs',hre⟩
  have hu : u ≠ [] := by
    intro h
    have he := perm.length_eq
    rw [hw,h] at he
    simp at he
    omega
  by_contra! hlt
  have ht0 := (lt_div_iff₀ hp).mp hlt
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  have bad := prot m u t hu ht.le ht' (by nlinarith [mul_le_mul_of_nonneg_right hm1 ht.le])
  exact (not_lt.mpr hre.le) (bad s hs')
end CyclicDualPhos.Q8
