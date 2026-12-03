import Parking.Support.ScenerySupportedMeasurable

/-!
# Restriction of supported scenery functionals

Scenery pairings on nested support balls agree under the inclusion of their test spaces.
-/-

open LatticeProb.Walk (sceneryBox)
open LatticeProb

noncomputable section
namespace Parking

/-- Tests supported in a ball are supported in every larger ball. -/
theorem scenerySupportedTests_mono {d : ℕ} {B B' : ℝ} (hBB' : B ≤ B') :
    scenerySupportedTests d B ≤ scenerySupportedTests d B' := by
  intro f hf x hx
  exact hf x (lt_of_le_of_lt hBB' hx)

/-- The continuous inclusion of supported test spaces for nested balls. -/
def scenerySupportedTestsInclusion {d : ℕ} {B B' : ℝ} (hBB' : B ≤ B') :
    scenerySupportedTests d B →L[ℝ] scenerySupportedTests d B' :=
  (scenerySupportedTests d B).subtypeL.codRestrict (scenerySupportedTests d B')
    (fun f => scenerySupportedTests_mono hBB' f.2)

@[simp] theorem scenerySupportedTestsInclusion_apply {d : ℕ} {B B' : ℝ}
    (hBB' : B ≤ B') (f : scenerySupportedTests d B) :
    (scenerySupportedTestsInclusion hBB' f).1 = f.1 := rfl

/-- Inclusion preserves the norm of a supported test. -/
theorem norm_scenerySupportedTestsInclusion {d : ℕ} {B B' : ℝ}
    (hBB' : B ≤ B') (f : scenerySupportedTests d B) :
    ‖scenerySupportedTestsInclusion hBB' f‖ = ‖f‖ := rfl

/-- The scenery functional on a smaller ball is the restriction of the actual
functional on the larger ball. -/
theorem scenePairSupported_eq_comp_inclusion {d : ℕ} {B B' R : ℝ}
    (hB : 0 < B) (hBB' : B ≤ B') (hR : 0 < R) (w : Data d) :
    scenePairSupported hB hR w =
      (scenePairSupported (lt_of_lt_of_le hB hBB') hR w).comp
        (scenerySupportedTestsInclusion hBB') := by
  ext f
  rfl

/-- The finite scenery sums over nested boxes agree for a test supported in the
smaller ball. -/
theorem scenePair_box_sum_eq_of_le {d : ℕ} {B B' R : ℝ}
    (hB : 0 < B) (hBB' : B ≤ B') (hR : 0 < R) (w : Data d)
    (f : scenerySupportedTests d B) :
    (∑ y ∈ sceneryBox d B R,
      R ^ (-(d : ℝ) / 2) * (confReal w y * f.1 (fun j => (y j : ℝ) / R))) =
    ∑ y ∈ sceneryBox d B' R,
      R ^ (-(d : ℝ) / 2) * (confReal w y * f.1 (fun j => (y j : ℝ) / R)) := by
  calc
    _ = scenePair w R f.1 :=
      ((scenePair_compact_box_linear hB hR w).1 f.1 (scenerySupportedTests_support f)).symm
    _ = _ := (scenePair_compact_box_linear (lt_of_lt_of_le hB hBB') hR w).1 f.1
      (fun x hx => le_trans (scenerySupportedTests_support f x hx) hBB')

end Parking
