import OMAStatements.S_mo_19750
import Mathlib

namespace OMA.MO19750P

open MeasureTheory OMA.S_mo_19750
open scoped ENNReal

theorem part1 (Ω S T : Type) [MeasurableSpace Ω] [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (μ : Measure Ω) (Y : ℕ → Ω → S) (π : S → T)
    (hY : ∀ n, Measurable (Y n)) (s n : ℕ) (w : Fin n → T) :
    blockProb μ (fun n x => π (Y n x)) s w = liftedProb μ Y π s w := by
  unfold blockProb liftedProb
  have hU : blockEvent (fun n x => π (Y n x)) s w =
      ⋃ v : {v : Fin n → S // ∀ i, π (v i) = w i}, blockEvent Y s v.val := by
    ext x
    simp only [blockEvent, Set.mem_ofPred_eq, Set.mem_iUnion]
    constructor
    · intro h
      exact ⟨⟨fun i => Y (s + i.val) x, h⟩, fun i => rfl⟩
    · rintro ⟨⟨v, hv⟩, hx⟩ i
      rw [hx i]
      exact hv i
  rw [hU, measure_iUnion]
  · rfl
  · intro v v' hvv'
    rw [Function.onFun, Set.disjoint_left]
    intro x hx hx'
    apply hvv'
    apply Subtype.ext
    funext i
    rw [← hx i, ← hx' i]
  · intro v
    have e : blockEvent Y s v.val = ⋂ i : Fin n, (Y (s + i.val)) ⁻¹' {v.val i} := by
      ext x
      simp [blockEvent]
    rw [e]
    exact MeasurableSet.iInter (fun i => (hY _) (measurableSet_singleton _))

theorem solved :
    ∀ (Ω S T : Type) [MeasurableSpace Ω] [Countable S] [MeasurableSpace S]
      [MeasurableSingletonClass S] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (Y : ℕ → Ω → S) (π : S → T), (∀ n, Measurable (Y n)) →
    let Z := fun n x => π (Y n x)
    (∀ (s n : ℕ) (w : Fin n → T), blockProb μ Z s w = liftedProb μ Y π s w) ∧
    (isMarkov μ Z ↔
      ∀ (s n : ℕ) (w : Fin (n + 1) → T) (z : T),
        liftedProb μ Y π s (Fin.snoc w z) *
            liftedProb μ Y π (s + n) ![w (Fin.last n)] =
          liftedProb μ Y π s w * liftedProb μ Y π (s + n) ![w (Fin.last n), z]) := by
  intro Ω S T _ _ _ _ μ _ Y π hY Z
  have h1 : ∀ (s n : ℕ) (w : Fin n → T), blockProb μ Z s w = liftedProb μ Y π s w :=
    fun s n w => part1 Ω S T μ Y π hY s n w
  refine ⟨h1, ?_⟩
  unfold isMarkov
  simp only [h1]

end OMA.MO19750P

theorem OMA.solution : type_of% @OMA.S_mo_19750.main := OMA.MO19750P.solved
