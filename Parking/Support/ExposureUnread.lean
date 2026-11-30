import Parking.Support.ExposureProduct

/-!
# Unread instruction stacks

The unread stacks are obtained by shifting each instruction stack by the
number of instructions already read at its site.
-/

open MeasureTheory
open scoped ENNReal Function

noncomputable section

namespace Parking

variable {d : ℕ}

/-- The instruction stacks indexed by levels relative to the current odometer. -/
def unreadStack (k : ℕ) (ω : Data d) (q : Site d × ℕ) : Site d :=
  ω.2.1 (q.1, U ω k q.1 + q.2)

/-- The family of unread instructions is measurable in the ambient sigma algebra. -/
theorem measurable_unreadStack (k : ℕ) : Measurable (unreadStack (d := d) k) := by
  refine Measurable.of_eval fun q => ?_
  refine LatticeProb.measurable_of_countable_partition
    (fun ω : Data d => U ω k q.1)
    ((measurable_U_expFiltration k q.1).mono (expFiltration_le d k) le_rfl)
    (fun ω => unreadStack k ω q)
    (fun n ω => ω.2.1 (q.1, n + q.2)) ?_ ?_
  · intro n
    exact (measurable_pi_apply (q.1, n + q.2)).comp (measurable_fst.comp measurable_snd)
  · intro ω
    rfl

/-- The deterministic unread-instruction product rule in extended nonnegative measure. -/
theorem exposure_core_measure (hd : 1 ≤ d) (ν : Measure ℤ) [IsProbabilityMeasure ν]
    (k : ℕ) (s : Finset (Site d × ℕ)) (f : Site d × ℕ → Site d)
    {A : Set (Data d)} (hA : MeasurableSet[expFiltration d k] A) :
    (law d ν) (prescribedSet d s f ∩ (A ∩ unreadSet d k s)) =
      (∏ q ∈ s, LatticeProb.instructionLaw q.1 ({f q} : Set (Site d))) *
        (law d ν) (A ∩ unreadSet d k s) := by
  classical
  have : ∀ q : Site d × ℕ, IsProbabilityMeasure (LatticeProb.instructionLaw q.1) :=
    fun q => LatticeProb.instructionLaw_isProbability hd q.1
  have : IsProbabilityMeasure (law d ν) := by
    have := LatticeProb.rankLaw_isProbability d
    unfold law LatticeProb.stackLaw LatticeProb.iidLaw
    infer_instance
  have hW : MeasurableSet (A ∩ unreadSet d k s) :=
    (expFiltration_le d k A hA).inter (measurableSet_unreadSet k s)
  have hc := exposure_core hd ν k s f hA
  rw [integral_indicator_const (1 : ℝ) ((measurableSet_prescribedSet s f).inter hW),
    integral_indicator_const (1 : ℝ) hW, smul_eq_mul, smul_eq_mul, mul_one, mul_one] at hc
  apply (ENNReal.toReal_eq_toReal_iff'
    (measure_ne_top (law d ν) _) (ENNReal.mul_ne_top
      (ENNReal.prod_ne_top fun q _ => measure_ne_top (LatticeProb.instructionLaw q.1) _)
      (measure_ne_top (law d ν) _))).mp
  rw [ENNReal.toReal_mul, ENNReal.toReal_prod]
  simpa only [instructionLaw_singleton hd, measureReal_def] using hc

/-- On an event fixing the offsets at the selected sites, unread instructions
have the product law. -/
theorem unreadStack_measure_of_fixed (hd : 1 ≤ d) (ν : Measure ℤ)
    [IsProbabilityMeasure ν] (k : ℕ) (s : Finset (Site d × ℕ))
    (f : Site d × ℕ → Site d) (n : Site d → ℕ)
    {T : Set (Data d)} (hT : MeasurableSet[expFiltration d k] T)
    (hfix : ∀ ω ∈ T, ∀ q ∈ s, U ω k q.1 = n q.1) :
    (law d ν) ((unreadStack k) ⁻¹'
        Set.pi (↑s : Set (Site d × ℕ)) (fun q => {f q}) ∩ T) =
      (law d ν) T * ∏ q ∈ s, LatticeProb.instructionLaw q.1 ({f q} : Set (Site d)) := by
  classical
  let g : Site d × ℕ → Site d × ℕ := fun q => (q.1, n q.1 + q.2)
  have hg : Function.Injective g := by
    rintro ⟨x, i⟩ ⟨y, j⟩ h
    have hx : x = y := congrArg Prod.fst h
    subst y
    have hi : n x + i = n x + j := congrArg Prod.snd h
    have : i = j := Nat.add_left_cancel hi
    subst j
    rfl
  let v : Site d × ℕ → Site d := fun q => f (Function.invFun g q)
  have hvg : ∀ q, v (g q) = f q := fun q => congrArg f (Function.leftInverse_invFun hg q)
  have hsub : T ⊆ unreadSet d k (s.image g) := by
    intro ω hω q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    change U ω k p.1 ≤ n p.1 + p.2
    rw [hfix ω hω p hp]
    exact Nat.le_add_right _ _
  have hTinter : T ∩ unreadSet d k (s.image g) = T := Set.inter_eq_left.mpr hsub
  have hsets : prescribedSet d (s.image g) v ∩ T =
      (unreadStack k) ⁻¹' Set.pi (↑s : Set (Site d × ℕ)) (fun q => {f q}) ∩ T := by
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_pi, Finset.mem_coe,
      Set.mem_singleton_iff, prescribedSet, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h, hω⟩
      refine ⟨?_, hω⟩
      intro q hq
      have he := h (g q) (Finset.mem_image.mpr ⟨q, hq, rfl⟩)
      rw [hvg] at he
      simpa only [unreadStack, g, hfix ω hω q hq] using he
    · rintro ⟨h, hω⟩
      refine ⟨?_, hω⟩
      intro q hq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
      rw [hvg]
      have he := h p hp
      simpa only [unreadStack, g, hfix ω hω p hp] using he
  have hprod : (∏ q ∈ s.image g, LatticeProb.instructionLaw q.1 ({v q} : Set (Site d))) =
      ∏ q ∈ s, LatticeProb.instructionLaw q.1 ({f q} : Set (Site d)) := by
    rw [Finset.prod_image hg.injOn]
    apply Finset.prod_congr rfl
    intro q hq
    simp only [g, hvg]
  have hc := exposure_core_measure hd ν k (s.image g) v hT
  rw [hTinter, hsets, hprod] at hc
  simpa only [mul_comm] using hc

/-- Finite cylinders of the unread stacks have the product law independently
of the exposure filtration. -/
theorem unreadStack_cylinder_measure (hd : 1 ≤ d) (ν : Measure ℤ)
    [IsProbabilityMeasure ν] (k : ℕ) {A : Set (Data d)}
    (hA : MeasurableSet[expFiltration d k] A) (s : Finset (Site d × ℕ))
    (f : Site d × ℕ → Site d) :
    (law d ν) ((unreadStack k) ⁻¹'
        Set.pi (↑s : Set (Site d × ℕ)) (fun q => {f q}) ∩ A) =
      (law d ν) A * ∏ q ∈ s, LatticeProb.instructionLaw q.1 ({f q} : Set (Site d)) := by
  classical
  let I := ↥(s.image Prod.fst)
  let F : Data d → I → ℕ := fun ω y => U ω k y.1
  let B : (I → ℕ) → Set (Data d) := fun t => A ∩ {ω | F ω = t}
  let E : Set (Data d) := (unreadStack k) ⁻¹'
    Set.pi (↑s : Set (Site d × ℕ)) (fun q => {f q})
  have hF : Measurable[expFiltration d k] F := by
    let : MeasurableSpace (Data d) := expFiltration d k
    exact Measurable.of_eval fun y => measurable_U_expFiltration k y.1
  have hB : ∀ t, MeasurableSet[expFiltration d k] (B t) := by
    let : MeasurableSpace (Data d) := expFiltration d k
    exact fun t => hA.inter (hF (measurableSet_singleton t))
  have hE : MeasurableSet E := (measurable_unreadStack k)
    (MeasurableSet.pi (Finset.countable_toSet s) fun _ _ => measurableSet_singleton _)
  have hdisj : Pairwise (Disjoint on B) := by
    intro t u htu
    apply Set.disjoint_left.mpr
    intro ω ht hu
    exact htu (ht.2.symm.trans hu.2)
  have hdisjE : Pairwise (Disjoint on fun t => E ∩ B t) := by
    intro t u htu
    exact (hdisj htu).mono Set.inter_subset_right Set.inter_subset_right
  have hBunion : (⋃ t, B t) = A := by
    ext ω
    simp [B]
  have hEunion : (⋃ t, E ∩ B t) = E ∩ A := by
    rw [← Set.inter_iUnion, hBunion]
  have hfiber : ∀ t, (law d ν) (E ∩ B t) =
      (law d ν) (B t) * ∏ q ∈ s, LatticeProb.instructionLaw q.1 ({f q} : Set (Site d)) := by
    intro t
    let n : Site d → ℕ := fun y => if h : y ∈ s.image Prod.fst then t ⟨y, h⟩ else 0
    apply unreadStack_measure_of_fixed hd ν k s f n (hB t)
    intro ω hω q hq
    have hq' : q.1 ∈ s.image Prod.fst := Finset.mem_image.mpr ⟨q, hq, rfl⟩
    have he := congrFun hω.2 ⟨q.1, hq'⟩
    simpa only [F, n, dite_eq_left hq'] using he
  change (law d ν) (E ∩ A) = _
  rw [← hEunion, measure_iUnion hdisjE (fun t => hE.inter (expFiltration_le d k _ (hB t))),
    ← hBunion, measure_iUnion hdisj (fun t => expFiltration_le d k _ (hB t))]
  simp_rw [hfiber]
  exact ENNReal.tsum_mul_right

end Parking
