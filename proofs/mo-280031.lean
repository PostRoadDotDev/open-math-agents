import OMAStatements.S_mo_280031
import Mathlib

namespace OMA.MO280031P

theorem solved : type_of% @OMA.S_mo_280031.main := by
  intro n hn a
  have hS : ∀ k, |a k| ≤ ∑ j : Fin n, |a j| := fun k =>
    Finset.single_le_sum (f := fun j => |a j|) (fun j _ => abs_nonneg (a j)) (Finset.mem_univ k)
  have hS0 : 0 ≤ ∑ j : Fin n, |a j| := Finset.sum_nonneg (fun j _ => abs_nonneg (a j))
  obtain ⟨i0, i1, hne⟩ : ∃ i0 i1 : Fin n, i0 ≠ i1 :=
    ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
  by_cases h0 : a i0 = 0
  · set x : Fin n → ℤ := fun i => if i = i0 then 1 else 0 with hx
    have x0 : x i0 = 1 := by simp [hx]
    have xo : ∀ i, i ≠ i0 → x i = 0 := by intro i h1; simp [hx, h1]
    refine ⟨x, ⟨i0, by rw [x0]; exact one_ne_zero⟩, ?_, ?_⟩
    · rw [Fintype.sum_eq_single i0 (fun i hi => by rw [xo i hi, mul_zero]), x0, h0, zero_mul]
    · intro i
      by_cases e0 : i = i0
      · subst e0; rw [x0, abs_one]; linarith
      · rw [xo i e0, abs_zero]; linarith
  · set x : Fin n → ℤ := fun i => if i = i0 then -a i1 else if i = i1 then a i0 else 0 with hx
    have x0 : x i0 = -a i1 := by simp [hx]
    have x1 : x i1 = a i0 := by simp [hx, hne.symm]
    have xo : ∀ i, i ≠ i0 → i ≠ i1 → x i = 0 := by intro i h1 h2; simp [hx, h1, h2]
    refine ⟨x, ⟨i1, by rw [x1]; exact h0⟩, ?_, ?_⟩
    · rw [Fintype.sum_eq_add i0 i1 hne (fun i hi => by rw [xo i hi.1 hi.2, mul_zero]), x0, x1]
      ring
    · intro i
      by_cases e0 : i = i0
      · subst e0; rw [x0, abs_neg]; linarith [hS i1]
      · by_cases e1 : i = i1
        · subst e1; rw [x1]; linarith [hS i0]
        · rw [xo i e0 e1, abs_zero]; linarith

end OMA.MO280031P

theorem OMA.solution : type_of% @OMA.S_mo_280031.main := OMA.MO280031P.solved
