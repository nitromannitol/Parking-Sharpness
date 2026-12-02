import Parking.Support.SpatWSceneryFdd
import Parking.Support.NearestEvents
import Parking.Support.NearestBallEvent

/-!
# Measurable spatial observations

The scenery and signed-density pairings and both floor-rescaled odometers can
be observed jointly on the same parking sample. The product is equipped with
the coordinate measurable structure. Finite lists of tests and points, and
countable selections of space-time points, are special cases.

This cylinder measurability does not construct a random distribution or a
continuous-function-valued random variable. In particular, identifying a
source distribution topology and establishing tightness and joint weak
convergence in the intended topology require further work.
-/

noncomputable section

namespace Parking

variable {d : ℕ} {ι κ ξ μ : Type*}

/-- Pairings and point evaluations of the rescaled fields on one sample. -/
def spatialObservation (R : ℝ) (φ : ι → (Fin d → ℝ) → ℝ)
    (p : κ → ℝ × (Fin d → ℝ)) (q : ξ → ℝ × (Fin d → ℝ))
    (χ : μ → (Fin d → ℝ) → ℝ) (w : Data d) :
    (ι → ℝ) × (κ → ℝ) × (ξ → ℝ) × (μ → ℝ) :=
  (fun i => scenePair w R (φ i),
   fun j => barDivisible w R (p j).1 (p j).2,
   fun j => barOdometer w R (q j).1 (q j).2,
   fun i => signedPair w R (χ i))

/-- The joint observation is measurable for the product cylinder σ-algebra.
The statement applies at every real scale; for the paper's distributional
pairings one additionally uses positive scale and compactly supported tests. -/
theorem measurable_spatialObservation (R : ℝ) (φ : ι → (Fin d → ℝ) → ℝ)
    (p : κ → ℝ × (Fin d → ℝ)) (q : ξ → ℝ × (Fin d → ℝ))
    (χ : μ → (Fin d → ℝ) → ℝ) :
    Measurable (spatialObservation R φ p q χ) := by
  exact (Measurable.of_eval fun _ => measurable_scenePair_any_R R).prodMk
    ((Measurable.of_eval fun j => measurable_barDivisible R (p j).1 (p j).2).prodMk
      ((Measurable.of_eval fun j => measurable_barOdometer R (q j).1 (q j).2).prodMk
        (Measurable.of_eval fun i => measurable_signedPair R (χ i))))

end Parking
