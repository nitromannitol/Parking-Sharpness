import Parking.Support.ExposureUnread

/-!
# Conditional law of the unread stacks

At each site the unread stack starts at the level given by the current
odometer. The entire field of these shifted stacks has the original product
law conditional on the exposure filtration. Agreement on the finite
cylinders determines the measure of this countable product.
-/

open MeasureTheory
open scoped ENNReal

namespace Parking

private theorem stack_measure_eq_of_cylinders {d : ℕ}
    {μ ρ : Measure (Site d × ℕ → Site d)} [IsFiniteMeasure ρ]
    (h : ∀ (s : Finset (Site d × ℕ)) (f : Site d × ℕ → Site d),
      μ (Set.pi (s : Set (Site d × ℕ)) (fun q => {f q})) =
        ρ (Set.pi (s : Set (Site d × ℕ)) (fun q => {f q}))) : μ = ρ := by
  classical
  let P (s : Finset (Site d × ℕ)) := ρ.map s.restrict
  have : ∀ s, IsFiniteMeasure (P s) := fun s => ρ.isFiniteMeasure_map s.restrict
  have hρ : IsProjectiveLimit ρ P := fun _ => rfl
  refine IsProjectiveLimit.unique ?_ hρ
  intro s
  apply Measure.ext_of_singleton
  intro f
  let g (q : Site d × ℕ) : Site d := if hq : q ∈ s then f ⟨q, hq⟩ else 0
  have hpre : s.restrict ⁻¹' ({f} : Set (s → Site d)) =
      Set.pi (s : Set (Site d × ℕ)) (fun q => {g q}) := by
    ext σ
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_pi]
    constructor
    · intro hσ q hq
      change q ∈ s at hq
      simpa only [g, dite_eq_left hq, Finset.restrict] using congrFun hσ ⟨q, hq⟩
    · intro hσ
      funext q
      simpa only [g, dite_eq_left q.2, Finset.restrict] using hσ q q.2
  change (μ.map s.restrict) {f} = (ρ.map s.restrict) {f}
  have hm : Measurable (s.restrict : (Site d × ℕ → Site d) → (s → Site d)) :=
    Finset.measurable_restrict s
  rw [Measure.map_apply (μ := μ) hm (measurableSet_singleton f),
    Measure.map_apply (μ := ρ) hm (measurableSet_singleton f), hpre]
  exact h s g

/-- The conditional law of the entire unread stack field after round `k` is the original
product of the site's transition laws. For every event in the exposure filtration, the
joint measure with the unread stacks factors as the event's mass times that product law. -/
theorem unreadStack_map_restrict_eq_smul {d : ℕ} (hd : 1 ≤ d) (ν : Measure ℤ)
    [IsProbabilityMeasure ν] (k : ℕ) {A : Set (Data d)}
    (hA : MeasurableSet[expFiltration d k] A) :
    ((law d ν).restrict A).map (unreadStack k) = (law d ν) A • LatticeProb.stackLaw d := by
  have : ∀ q : Site d × ℕ, IsProbabilityMeasure (LatticeProb.instructionLaw q.1) :=
    fun q => LatticeProb.instructionLaw_isProbability hd q.1
  have : IsProbabilityMeasure (LatticeProb.stackLaw d) := by
    unfold LatticeProb.stackLaw
    infer_instance
  have := LatticeProb.rankLaw_isProbability d
  have : IsProbabilityMeasure (LatticeProb.iidLaw d ν) := by
    unfold LatticeProb.iidLaw
    infer_instance
  have : IsProbabilityMeasure (law d ν) := by
    unfold law
    infer_instance
  have := (LatticeProb.stackLaw d).smul_finite (measure_ne_top (law d ν) A)
  apply stack_measure_eq_of_cylinders
  intro s f
  have hs : MeasurableSet (Set.pi (s : Set (Site d × ℕ)) (fun q => {f q})) :=
    MeasurableSet.pi (Finset.countable_toSet s) (fun _ _ => measurableSet_singleton _)
  rw [Measure.map_apply (measurable_unreadStack k) hs,
    Measure.restrict_apply ((measurable_unreadStack k) hs), Measure.smul_apply, smul_eq_mul,
    LatticeProb.stackLaw, Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  exact unreadStack_cylinder_measure hd ν k hA s f

end Parking
