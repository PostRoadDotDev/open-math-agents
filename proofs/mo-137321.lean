import OMAStatements.S_mo_137321
import Mathlib

namespace OMA.MO137321P

open Matrix OMA.S_mo_137321

theorem part1 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (B : ℕ)
    (hB : bounds (realPoints A b) B) :
    search A b B = true ↔ ∃ x : Fin n → ℤ, feasible A b x := by
  unfold search
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨_, hw⟩
  · rintro ⟨x, hx⟩
    have hreal : (fun i => (x i : ℝ)) ∈ realPoints A b := by
      intro i
      have h1 := hx i
      have e : (A.map (Int.cast : ℤ → ℝ) *ᵥ (fun j => (x j : ℝ))) i = (((A *ᵥ x) i : ℤ) : ℝ) := by
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply]
        push_cast
        rfl
      rw [e]
      exact_mod_cast h1
    have hint : ∀ i, |x i| ≤ (B : ℤ) := by
      intro i
      have h1 := hB _ hreal i
      exact_mod_cast h1
    have hbd : ∀ i, (x i + B).toNat < 2 * B + 1 := by
      intro i
      have h1 := abs_le.mp (hint i)
      omega
    refine ⟨fun i => ⟨(x i + B).toNat, hbd i⟩, ?_⟩
    have hx' : latticePoint B (fun i => (⟨(x i + B).toNat, hbd i⟩ : Fin (2 * B + 1))) = x := by
      funext i
      have h1 := abs_le.mp (hint i)
      simp only [latticePoint]
      omega
    rw [hx']
    exact hx

theorem part2 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ)
    (h : Bornology.IsBounded (realPoints A b)) : ∃ B : ℕ, bounds (realPoints A b) B := by
  obtain ⟨R, hR⟩ := h.exists_norm_le
  refine ⟨⌈R⌉₊, fun x hx i => ?_⟩
  have h1 := hR x hx
  have h2 : |x i| ≤ ‖x‖ := by
    have := norm_le_pi_norm x i
    rwa [Real.norm_eq_abs] at this
  have h3 := Nat.le_ceil R
  linarith

theorem part3 {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ) (B : ℕ)
    (U V : Matrix (Fin n) (Fin m) ℝ) (hUV : ∀ i j, 0 ≤ U i j ∧ 0 ≤ V i j)
    (hU : U * A.map (Int.cast : ℤ → ℝ) = 1) (hV : V * A.map (Int.cast : ℤ → ℝ) = -1)
    (hb : ∀ i, (U *ᵥ (fun j => (b j : ℝ))) i ≤ (B : ℝ) ∧
      (V *ᵥ (fun j => (b j : ℝ))) i ≤ (B : ℝ)) :
    bounds (realPoints A b) B := by
  intro x hx i
  have e1 : x = U *ᵥ (A.map (Int.cast : ℤ → ℝ) *ᵥ x) := by
    rw [Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
  have e2 : -x = V *ᵥ (A.map (Int.cast : ℤ → ℝ) *ᵥ x) := by
    rw [Matrix.mulVec_mulVec, hV, Matrix.neg_mulVec, Matrix.one_mulVec]
  have mono : ∀ (W : Matrix (Fin n) (Fin m) ℝ), (∀ i j, 0 ≤ W i j) → ∀ i,
      (W *ᵥ (A.map (Int.cast : ℤ → ℝ) *ᵥ x)) i ≤ (W *ᵥ (fun j => (b j : ℝ))) i := by
    intro W hW i
    simp only [Matrix.mulVec, dotProduct]
    apply Finset.sum_le_sum
    intro j _
    exact mul_le_mul_of_nonneg_left (hx j) (hW i j)
  have h1 : x i ≤ B := by
    have h := mono U (fun i j => (hUV i j).1) i
    rw [← e1] at h
    linarith [(hb i).1]
  have h2 : -x i ≤ B := by
    have h := mono V (fun i j => (hUV i j).2) i
    rw [← e2] at h
    simp only [Pi.neg_apply] at h
    linarith [(hb i).2]
  rw [abs_le]
  constructor <;> linarith

theorem solved : ∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℤ) (b : Fin m → ℤ),
    (∀ B : ℕ, bounds (realPoints A b) B →
      (search A b B = true ↔ ∃ x : Fin n → ℤ, feasible A b x)) ∧
    (Bornology.IsBounded (realPoints A b) → ∃ B : ℕ, bounds (realPoints A b) B) ∧
    (∀ (B : ℕ) (U V : Matrix (Fin n) (Fin m) ℝ),
      (∀ i j, 0 ≤ U i j ∧ 0 ≤ V i j) →
      U * A.map (Int.cast : ℤ → ℝ) = 1 →
      V * A.map (Int.cast : ℤ → ℝ) = -1 →
      (∀ i, (U *ᵥ (fun j => (b j : ℝ))) i ≤ (B : ℝ) ∧
        (V *ᵥ (fun j => (b j : ℝ))) i ≤ (B : ℝ)) →
      bounds (realPoints A b) B) := by
  intro m n A b
  exact ⟨fun B hB => part1 A b B hB, part2 A b,
    fun B U V hUV hU hV hb => part3 A b B U V hUV hU hV hb⟩

end OMA.MO137321P

theorem OMA.solution : type_of% @OMA.S_mo_137321.main := OMA.MO137321P.solved
