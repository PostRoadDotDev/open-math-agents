import OMAStatements.S_mo_366523
import Mathlib

namespace OMA.MO366523P

open TopologicalSpace

theorem second : SecondCountableTopology (CofiniteTopology ℕ) := by
  refine ⟨⟨{U | IsOpen U}, ?_, (TopologicalSpace.generateFrom_setOf_isOpen _).symm⟩⟩
  apply Set.Countable.mono (s₂ := insert ∅
    (Set.range (fun s : Finset ℕ => ((CofiniteTopology.of '' (s : Set ℕ))ᶜ : Set (CofiniteTopology ℕ)))))
  · intro U hU
    rw [Set.mem_setOf_eq, CofiniteTopology.isOpen_iff'] at hU
    rcases hU with h | h
    · left; exact h
    · right
      refine ⟨h.toFinset.image CofiniteTopology.of.symm, ?_⟩
      ext x
      simp
  · exact (Set.countable_range _).insert _

theorem compact : CompactSpace (CofiniteTopology ℕ) :=
  ⟨NoetherianSpace.isCompact _⟩

theorem connected : ConnectedSpace (CofiniteTopology ℕ) := inferInstance

end OMA.MO366523P

theorem OMA.solution : type_of% @OMA.S_mo_366523.main := by
  haveI := OMA.MO366523P.second
  haveI := OMA.MO366523P.compact
  haveI := OMA.MO366523P.connected
  exact ⟨⟨inferInstance, inferInstance, inferInstance⟩, ⟨inferInstance, inferInstance, inferInstance⟩⟩
