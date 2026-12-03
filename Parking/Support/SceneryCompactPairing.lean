import Parking.Support.SpatWSceneryFdd

/-!
# Compactly supported scenery pairings

At every positive scale the scenery pairing is a finite sum on a common box and is
linear in tests supported on that box.
-/

open LatticeProb.Walk (sceneryBox)
open LatticeProb

noncomputable section
namespace Parking

private theorem mem_sceneryBox_of_ne_zero_pos {d : ℕ} {f : (Fin d → ℝ) → ℝ}
    {B R : ℝ} (hB : 0 < B) (hR : 0 < R)
    (hbound : ∀ x, f x ≠ 0 → ‖x‖ ≤ B) {y : Site d}
    (hy : f (fun i => (y i : ℝ) / R) ≠ 0) : y ∈ sceneryBox d B R := by
  have hnorm : ‖(fun i => (y i : ℝ) / R)‖ ≤ B := hbound _ hy
  have hcoord : ∀ i, |(y i : ℝ) / R| ≤ B := by
    intro i
    have h := (pi_norm_le_iff_of_nonneg hB.le).mp hnorm i
    simpa [Real.norm_eq_abs, abs_div, abs_of_pos hR] using h
  rw [sceneryBox, LatticeProb.mem_boxFinset_iff]
  intro i
  have h1 : |(y i : ℝ)| ≤ B * R := by
    have h2 := hcoord i
    rw [abs_div, abs_of_pos hR, div_le_iff₀ hR] at h2
    exact h2
  have h3 : (|y i| : ℝ) ≤ (⌈B * R⌉₊ : ℝ) := by
    calc (|y i| : ℝ) = |(y i : ℝ)| := by norm_cast
      _ ≤ B * R := h1
      _ ≤ (⌈B * R⌉₊ : ℝ) := Nat.le_ceil _
  have h4 : |y i| ≤ (⌈B * R⌉₊ : ℤ) := by exact_mod_cast h3
  simpa [sub_zero] using h4

private theorem scenePair_eq_box_pos {d : ℕ} {φ : (Fin d → ℝ) → ℝ} {B R : ℝ}
    (hB : 0 < B) (hR : 0 < R) (hφ : ∀ x, φ x ≠ 0 → ‖x‖ ≤ B) (w : Data d) :
    scenePair w R φ = ∑ y ∈ sceneryBox d B R,
      R ^ (-(d : ℝ) / 2) * (confReal w y * φ (fun j => (y j : ℝ) / R)) := by
  show R ^ (-(d : ℝ) / 2) * ∑' y : Site d, (w.1 y : ℝ) * φ (fun j => (y j : ℝ) / R) = _
  rw [← Finset.mul_sum]
  congr 1
  apply tsum_eq_sum
  intro y hy
  by_contra hne
  apply hy
  apply mem_sceneryBox_of_ne_zero_pos hB hR hφ
  intro hz
  exact hne (by rw [hz, mul_zero])

/-- On a fixed support box, the positive-scale pairing is the finite scenery sum and
is linear in the test function for every realization of the same scenery. -/
theorem scenePair_compact_box_linear {d : ℕ} {B R : ℝ} (hB : 0 < B) (hR : 0 < R)
    (w : Data d) :
    (∀ φ : (Fin d → ℝ) → ℝ, (∀ x, φ x ≠ 0 → ‖x‖ ≤ B) →
      scenePair w R φ = ∑ y ∈ sceneryBox d B R,
        R ^ (-(d : ℝ) / 2) * (confReal w y * φ (fun j => (y j : ℝ) / R))) ∧
    (∀ φ ψ : (Fin d → ℝ) → ℝ,
      (∀ x, φ x ≠ 0 → ‖x‖ ≤ B) → (∀ x, ψ x ≠ 0 → ‖x‖ ≤ B) →
      scenePair w R (fun x => φ x + ψ x) = scenePair w R φ + scenePair w R ψ) ∧
    (∀ (φ : (Fin d → ℝ) → ℝ) (c : ℝ), (∀ x, φ x ≠ 0 → ‖x‖ ≤ B) →
      scenePair w R (fun x => c * φ x) = c * scenePair w R φ) := by
  refine ⟨fun φ hφ => scenePair_eq_box_pos hB hR hφ w, ?_, ?_⟩
  · intro φ ψ hφ hψ
    have hsum : ∀ x, φ x + ψ x ≠ 0 → ‖x‖ ≤ B := by
      intro x hx
      by_cases h : φ x = 0
      · apply hψ x
        intro hzero
        exact hx (by rw [h, hzero, add_zero])
      · exact hφ x h
    rw [scenePair_eq_box_pos hB hR hsum w, scenePair_eq_box_pos hB hR hφ w,
      scenePair_eq_box_pos hB hR hψ w, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y hy
    ring
  · intro φ c hφ
    have hmul : ∀ x, c * φ x ≠ 0 → ‖x‖ ≤ B := by
      intro x hx
      apply hφ x
      intro hzero
      exact hx (by rw [hzero, mul_zero])
    rw [scenePair_eq_box_pos hB hR hmul w, scenePair_eq_box_pos hB hR hφ w,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y hy
    ring

end Parking
