import OMAStatements.S_mo_479630
import Mathlib

namespace OMA.MO479630P

open OMA.S_mo_479630

universe u v

theorem part1 (l : Ordinal.{u}) (D : Type v) [CompleteLattice D] (a : Set.Iio l → D) :
    Monotone a ↔ a ≤ box a := by
  constructor
  · intro hm i
    exact le_iInf (fun j : {j // i < j} => hm j.2.le)
  · intro h i j hij
    rcases hij.lt_or_eq with hlt | heq
    · exact (h i).trans (iInf_le (fun j : {j // i < j} => a j.1) ⟨j, hlt⟩)
    · rw [heq]

theorem part2 (D : Type v) [CompleteLattice D] (a : ℕ → D) (hm : Monotone a) :
    box a = fun n => a (n + 1) := by
  funext n
  apply le_antisymm
  · exact iInf_le (fun j : {j // n < j} => a j.1) ⟨n + 1, Nat.lt_succ_self n⟩
  · exact le_iInf (fun j : {j // n < j} => hm (Nat.succ_le_of_lt j.2))

theorem part3 : ¬ ∃ f : WithTop ℕ → WithTop ℕ,
    ∀ a : WithTop ℕ → Bool, Monotone a ↔ ∀ i, a i ≤ a (f i) := by
  rintro ⟨f, hf⟩
  have hge : ∀ i, i ≤ f i := by
    intro i
    by_contra hlt
    have hmono : Monotone (fun x : WithTop ℕ => decide (i ≤ x)) := by
      intro x y hxy
      rw [Bool.le_iff_imp]
      simp only [decide_eq_true_eq]
      exact fun h => h.trans hxy
    have h1 := (hf _).mp hmono i
    rw [Bool.le_iff_imp] at h1
    simp only [decide_eq_true_eq] at h1
    exact hlt (h1 le_rfl)
  have htop : f ⊤ = ⊤ := top_le_iff.mp (hge ⊤)
  have hex : ∃ n : ℕ, f n = ⊤ := by
    by_contra hne
    push Not at hne
    have hcond : ∀ i, (fun x : WithTop ℕ => decide (x ≠ ⊤)) i ≤
        (fun x : WithTop ℕ => decide (x ≠ ⊤)) (f i) := by
      intro i
      induction i using WithTop.recTopCoe with
      | top => simp
      | coe n => simp [hne n]
    have hmono := (hf _).mpr hcond
    have h2 := hmono (le_top : ((0 : ℕ) : WithTop ℕ) ≤ ⊤)
    simp at h2
    exact absurd h2 (by decide)
  obtain ⟨n, hn⟩ := hex
  have hcond : ∀ i, (fun x : WithTop ℕ => decide (x = (n : WithTop ℕ) ∨ x = ⊤)) i ≤
      (fun x : WithTop ℕ => decide (x = (n : WithTop ℕ) ∨ x = ⊤)) (f i) := by
    intro i
    by_cases h1 : i = n
    · subst h1; simp [hn]
    · by_cases h2 : i = ⊤
      · subst h2; simp [htop]
      · simp [h1, h2]
  have hmono := (hf _).mpr hcond
  have h3 := hmono (WithTop.coe_le_coe.mpr (Nat.le_succ n))
  simp at h3
  exact absurd h3 (by decide)

theorem solved :
    (∀ (l : Ordinal.{u}) (D : Type v) [CompleteLattice D] (a : Set.Iio l → D),
        Monotone a ↔ a ≤ box a) ∧
      (∀ (D : Type v) [CompleteLattice D] (a : ℕ → D),
        Monotone a → box a = fun n => a (n + 1)) ∧
      ¬ ∃ f : WithTop ℕ → WithTop ℕ,
        ∀ a : WithTop ℕ → Bool, Monotone a ↔ ∀ i, a i ≤ a (f i) :=
  ⟨fun l D _ a => part1 l D a, fun D _ a hm => part2 D a hm, part3⟩

end OMA.MO479630P

theorem OMA.solution : type_of% @OMA.S_mo_479630.main := OMA.MO479630P.solved
