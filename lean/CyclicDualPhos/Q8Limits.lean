module
public import CyclicDualPhos.Q8Bridge
public import CyclicDualPhos.Q8Local
public import CyclicDualPhos.Q8ThresholdDiff
public import CyclicDualPhos.Q8High
/-! Exclude a subsequential violation after scaling, including a limit at the origin. -/
@[expose] public section
noncomputable section
namespace CyclicDualPhos.Q8.Edge
open Complex Filter Topology

def invN (k : ℕ) : ℝ := 1 / (4 * (k : ℝ))
structure Regime (k m : ℕ → ℕ) (t : ℕ → ℝ) (L : ℝ) : Prop where
  hk : ∀ i, 0 < k i
  hp : Tendsto (fun i => invN (k i)) atTop (𝓝 0)
  hh : Tendsto (fun i => 4 * (m i : ℝ) * invN (k i)) atTop (𝓝 0)
  ht : Tendsto t atTop (𝓝 0)
  hl : Tendsto (fun i => (m i : ℝ) * t i) atTop (𝓝 L)

variable {k m : ℕ → ℕ} {t : ℕ → ℝ} {L : ℝ}

lemma regime_of (hk : ∀ i, 0 < k i) (hm : Tendsto m atTop atTop)
    (hs : Tendsto (fun i => (m i : ℝ) / (4 * (k i : ℝ))) atTop (𝓝 0))
    (hl : Tendsto (fun i => (m i : ℝ) * t i) atTop (𝓝 L)) : Regime k m t L := by
  have h : Tendsto (fun i => (m i : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  refine ⟨hk, ?_, ?_, ?_, hl⟩
  · apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs
    · exact Eventually.of_forall fun i => by unfold invN; positivity
    · filter_upwards [h.eventually (eventually_ge_atTop 1)] with i hi
      exact div_le_div_of_nonneg_right hi (by positivity)
  · have hh := (tendsto_const_nhds (x := (4:ℝ))).mul hs
    rw [mul_zero] at hh
    exact hh.congr' (Eventually.of_forall fun i => by unfold invN; ring)
  · apply (hl.div_atTop h).congr'
    filter_upwards [h.eventually (eventually_gt_atTop 0)] with i hi
    exact mul_div_cancel_left₀ _ hi.ne'

lemma Regime.subseq (H : Regime k m t L) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Regime (k ∘ φ) (m ∘ φ) (t ∘ φ) L :=
  ⟨fun i => H.hk (φ i), H.hp.comp hφ, H.hh.comp hφ, H.ht.comp hφ, H.hl.comp hφ⟩

lemma Regime.pp (H : Regime k m t L) (i : ℕ) : 0 < invN (k i) := by
  have := H.hk i
  unfold invN
  positivity

lemma Regime.ha (H : Regime k m t L) (b : Bool) :
    Tendsto (fun i => delta (t i) b) atTop (𝓝 0) := by
  cases b
  · simpa [delta] using H.ht.neg
  · exact H.ht

lemma Regime.hu (H : Regime k m t L) (b : Bool) :
    Tendsto (fun i => direction b ((m i : ℝ) * t i)) atTop (𝓝 (direction b L)) := by
  cases b
  · exact tendsto_const_nhds.mul H.hl.neg
  · exact tendsto_const_nhds.mul H.hl

def zeroAt (k m : ℕ → ℕ) (t : ℕ → ℝ) (b : Bool) (i : ℕ) (z : ℂ) :=
  F (invN (k i)) (↑(4 * (m i : ℝ) * invN (k i))) (delta (t i) b)
    (↑(direction b ((m i : ℝ) * t i) * invN (k i))) z = 0

lemma Regime.root (H : Regime k m t L) (b : Bool) (z : ℂ) (hc : critical z)
    (hz : z.re = 0 ∧ dz z ≠ 0) :
    ∃ f : ℕ → ℂ, Tendsto f atTop (𝓝 z) ∧ (∀ᶠ i in atTop, zeroAt k m t b i (f i)) ∧
      Tendsto (fun i => (f i).re / invN (k i)) atTop (𝓝 (shift z (direction b L))) ∧
      ∀ g : ℕ → ℂ, Tendsto g atTop (𝓝 z) →
        (∀ᶠ i in atTop, zeroAt k m t b i (g i)) → ∀ᶠ i in atTop, f i = g i :=
  local_branch z hz.1 hz.2 ((line0 z).trans hc) (derive z)
    (smooth4 z).hasStrictFDerivAt (dZ z) (dP z) (dQ z) _ _ _ _ _ H.hp H.hh
    (H.ha b) (H.hu b) (Eventually.of_forall H.pp)

lemma Regime.growing (H : Regime k m t L) (b : Bool) (z : ℂ) (hc : critical z)
    (hz : z.re = 0 ∧ dz z ≠ 0) (hn : z ≠ 0) (hp : 0 < shift z (direction b L)) :
    ∀ᶠ i in atTop, ∃ s : ℂ, mode (m i) (word (k i) b) (t i) s ∧ 0 < s.re := by
  obtain ⟨f,hf,he,hr,_⟩ := H.root b z hc hz
  filter_upwards [bridge k m t b H.hk H.hp H.ht f z hf, hf.eventually_ne hn, he,
    hr.eventually_const_lt hp] with i hi hfi hei hri
  refine ⟨_, hi.mpr ⟨hfi,hei⟩, ?_⟩
  have ha := (div_pos_iff_of_pos_right (H.pp i)).mp hri
  simpa [invN, mul_re] using mul_pos (H.pp i) ha

lemma Regime.limit (H : Regime k m t L) (b : Bool) {g : ℕ → ℂ} {z : ℂ}
    (hg : Tendsto g atTop (𝓝 z)) (he : ∀ᶠ i in atTop, zeroAt k m t b i (g i)) :
    critical z := by
  have r {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) :
      Tendsto (fun i => (a i : ℂ)) atTop (𝓝 0) := by
    simpa only [ofReal_zero,Function.comp_def] using
      (continuous_ofReal.tendsto (0:ℝ)).comp ha
  have q := (H.hu b).mul H.hp
  rw [mul_zero] at q
  have hv := ((r H.hp).prodMk_nhds ((r H.hh).prodMk_nhds
    ((r (H.ha b)).prodMk_nhds (r q)))).prodMk_nhds hg
  have hj := (smooth4 z).continuousAt.tendsto.comp hv
  unfold critical
  rw [← line0]
  exact tendsto_nhds_unique (hj.congr' (show _ =ᶠ[atTop] (fun _ => (0:ℂ)) from he))
    tendsto_const_nhds

lemma Regime.exclude (H : Regime k m t L) (b : Bool)
    (simpleRoot : ∀ {z}, critical z → z.re = 0 ∧ dz z ≠ 0)
    (down : ∀ {z}, critical z → z ≠ 0 → shift z (direction b L) < 0)
    {g : ℕ → ℂ} {z : ℂ} (hg : Tendsto g atTop (𝓝 z))
    (bad : ∀ i, mode (m i) (word (k i) b) (t i) (↑(invN (k i)) * g i) ∧
      0 ≤ (↑(invN (k i)) * g i).re) : False := by
  have h : ∀ᶠ i in atTop, g i ≠ 0 ∧ zeroAt k m t b i (g i) := by
    filter_upwards [bridge k m t b H.hk H.hp H.ht g z hg] with i hi
    exact hi.mp (bad i).1
  have he := h.mono fun _ hi => hi.2
  have hc := H.limit b hg he
  obtain ⟨f,_,_,hr,hu⟩ := H.root b z hc (simpleRoot hc)
  have hf := hu g hg he
  by_cases hn : z = 0
  · subst z
    have h0 := hu (fun _ => 0) tendsto_const_nhds (Eventually.of_forall fun _ => F_zero _ _ _ _)
    obtain ⟨i,hi,hfi,hi0⟩ := (h.and (hf.and h0)).exists
    exact hi.1 (hfi.symm.trans hi0)
  obtain ⟨i,hfi,hi⟩ := (hf.and (hr.eventually_lt_const (down hc hn))).exists
  rw [hfi] at hi
  have hn' : (g i).re < 0 := by simpa using (div_lt_iff₀ (H.pp i)).mp hi
  apply (not_lt_of_ge (bad i).2)
  simpa [mul_re] using mul_neg_of_pos_of_neg (H.pp i) hn'

lemma Regime.protect (H : Regime k m t L) (b : Bool) (hL : L < 2)
    (ht : ∀ i, 0 ≤ t i)
    (gain : ∀ {s : ℂ} {a : ℝ}, 0 ≤ s.re → 0 ≤ a → a ≤ 1/1000 → LocalGain s a)
    (simpleRoot : ∀ {z}, critical z → z.re = 0 ∧ dz z ≠ 0)
    (down : ∀ {z}, critical z → z ≠ 0 → shift z (direction b L) < 0) :
    ∀ᶠ i in atTop, stable (m i) (word (k i) b) (t i) := by
  obtain ⟨I,hI⟩ := eventually_atTop.mp
    ((H.ht.eventually_lt_const (show (0:ℝ) < 1/1000 by norm_num)).and
      (H.hl.eventually_lt_const hL))
  rw [eventually_atTop]
  unfold stable
  by_contra! bad
  have seq : ∀ a : ℕ, ∃ i : ℕ, ∃ z : ℂ, a ≤ i ∧ ‖z‖ ≤ 30000000000 ∧
      mode (m i) (word (k i) b) (t i) (↑(invN (k i)) * z) ∧
      0 ≤ (↑(invN (k i)) * z).re := by
    intro a
    obtain ⟨i,hi,s,hmode,hs⟩ := bad (max a I)
    obtain ⟨sm,mt⟩ := hI i (le_trans (le_max_right a I) hi)
    have hk := H.hk i
    have len : (word (k i) b).length = 4 * k i := by simp [word]; omega
    have nw : word (k i) b ≠ [] := by intro he; rw [he] at len; simp at len; omega
    obtain ⟨ne,v,hv,e⟩ := (mode_iff nw).mp hmode
    have run : Run s (t i) (m i) (word (k i) b) v :=
      ⟨hs,ne,ht i,sm.le,hv,nw,e⟩
    have cut := cutoff run (gain hs (ht i) sm.le) (blocks_word _ _) mt.le
    rw [len] at cut
    let d : ℝ := 4 * (k i : ℝ)
    have hd : 0 < d := by unfold d; positivity
    have cancel : (invN (k i) : ℂ) * (↑d * s) = s := by
      rw [← mul_assoc, ← ofReal_mul, show invN (k i) * d = 1 from one_div_mul_cancel hd.ne']
      simp
    refine ⟨i, ↑d * s, le_trans (le_max_left a I) hi, ?_, by rw [cancel]; exact hmode,
      by rw [cancel]; exact hs⟩
    rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos hd]
    push_cast at cut
    exact cut
  choose φ g hg using seq
  have hφ : Tendsto φ atTop atTop := tendsto_atTop_mono (fun i => (hg i).1) tendsto_id
  have mem : ∀ i, g i ∈ Metric.closedBall (0:ℂ) 30000000000 :=
    fun i => by simpa [Metric.mem_closedBall] using (hg i).2.1
  obtain ⟨z,_,ψ,hψ,hg'⟩ := (isCompact_closedBall _ _).tendsto_subseq mem
  exact (H.subseq (hφ.comp hψ.tendsto_atTop)).exclude b simpleRoot down hg'
    (fun i => (hg (ψ i)).2.2)
end CyclicDualPhos.Q8.Edge
