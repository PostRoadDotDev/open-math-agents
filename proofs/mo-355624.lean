import OMAStatements.S_mo_355624

namespace OMA.Mo355624

open Module

/-- The truncated tensor algebra `ℚ ⊕ V ⊕ (V ⊗ V)` on `V = ℚ⁴`, in coordinates. -/
structure TA where
  a : ℚ
  v : Fin 4 → ℚ
  w : Fin 4 → Fin 4 → ℚ

namespace TA

lemma ext' {x y : TA} (ha : x.a = y.a) (hv : ∀ i, x.v i = y.v i)
    (hw : ∀ i j, x.w i j = y.w i j) : x = y := by
  cases x; cases y
  simp only at ha hv hw
  subst ha
  congr
  · exact funext hv
  · exact funext fun i => funext (hw i)

/-- Coordinates. -/
def e : TA ≃ ℚ × (Fin 4 → ℚ) × (Fin 4 → Fin 4 → ℚ) where
  toFun x := (x.a, x.v, x.w)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : AddCommGroup TA := e.addCommGroup
instance : Module ℚ TA := e.module ℚ

@[simp] lemma add_a (x y : TA) : (x + y).a = x.a + y.a := rfl
@[simp] lemma add_v (x y : TA) : (x + y).v = x.v + y.v := rfl
@[simp] lemma add_w (x y : TA) : (x + y).w = x.w + y.w := rfl
@[simp] lemma sub_a (x y : TA) : (x - y).a = x.a - y.a := rfl
@[simp] lemma sub_v (x y : TA) : (x - y).v = x.v - y.v := rfl
@[simp] lemma sub_w (x y : TA) : (x - y).w = x.w - y.w := rfl
@[simp] lemma zero_a : (0 : TA).a = 0 := rfl
@[simp] lemma zero_v : (0 : TA).v = 0 := rfl
@[simp] lemma zero_w : (0 : TA).w = 0 := rfl
@[simp] lemma smul_a (r : ℚ) (x : TA) : (r • x).a = r * x.a := rfl
@[simp] lemma smul_v (r : ℚ) (x : TA) : (r • x).v = r • x.v := rfl
@[simp] lemma smul_w (r : ℚ) (x : TA) : (r • x).w = r • x.w := rfl

instance : Mul TA :=
  ⟨fun x y => ⟨x.a * y.a, x.a • y.v + y.a • x.v,
    x.a • y.w + y.a • x.w + fun i j => x.v i * y.v j⟩⟩
instance : One TA := ⟨⟨1, 0, 0⟩⟩

@[simp] lemma mul_a (x y : TA) : (x * y).a = x.a * y.a := rfl
@[simp] lemma mul_v (x y : TA) : (x * y).v = x.a • y.v + y.a • x.v := rfl
@[simp] lemma mul_w (x y : TA) :
    (x * y).w = x.a • y.w + y.a • x.w + fun i j => x.v i * y.v j := rfl
@[simp] lemma one_a : (1 : TA).a = 1 := rfl
@[simp] lemma one_v : (1 : TA).v = 0 := rfl
@[simp] lemma one_w : (1 : TA).w = 0 := rfl

instance : Ring TA :=
  { (inferInstance : AddCommGroup TA), (inferInstance : Mul TA),
      (inferInstance : One TA) with
    mul_assoc := by
      intro x y z; refine ext' ?_ (fun i => ?_) (fun i j => ?_) <;> simp <;> ring
    one_mul := by intro x; refine ext' ?_ (fun i => ?_) (fun i j => ?_) <;> simp
    mul_one := by intro x; refine ext' ?_ (fun i => ?_) (fun i j => ?_) <;> simp
    left_distrib := by
      intro x y z; refine ext' ?_ (fun i => ?_) (fun i j => ?_) <;> simp <;> ring
    right_distrib := by
      intro x y z; refine ext' ?_ (fun i => ?_) (fun i j => ?_) <;> simp <;> ring
    zero_mul := by intro x; refine ext' ?_ (fun i => ?_) (fun i j => ?_) <;> simp
    mul_zero := by intro x; refine ext' ?_ (fun i => ?_) (fun i j => ?_) <;> simp }

instance : Algebra ℚ TA :=
  Algebra.ofModule
    (fun r x y => by refine ext' ?_ (fun i => ?_) (fun i j => ?_) <;> simp <;> ring)
    (fun r x y => by refine ext' ?_ (fun i => ?_) (fun i j => ?_) <;> simp <;> ring)

/-- Coordinates, as a linear equivalence. -/
def lin : TA ≃ₗ[ℚ] ℚ × (Fin 4 → ℚ) × (Fin 4 → Fin 4 → ℚ) :=
  { e with map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

instance : FiniteDimensional ℚ TA := LinearEquiv.finiteDimensional lin.symm

lemma finrank_TA : finrank ℚ TA = 21 := by
  rw [lin.finrank_eq]
  simp [Module.finrank_prod, Module.finrank_pi_fintype]

/-- The degree-one coordinate. -/
def pv : TA →ₗ[ℚ] (Fin 4 → ℚ) where
  toFun x := x.v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma ker_pv_le_center :
    LinearMap.ker pv ≤ Subalgebra.toSubmodule (Subalgebra.center ℚ TA) := by
  intro x hx
  have hx' : x.v = 0 := hx
  rw [Subalgebra.mem_toSubmodule, Subalgebra.mem_center_iff]
  intro y
  refine ext' ?_ (fun i => ?_) (fun i j => ?_) <;> simp [hx'] <;> ring

lemma finrank_center : 17 ≤ finrank ℚ (Subalgebra.center ℚ TA) := by
  have hsurj : LinearMap.range pv = ⊤ :=
    LinearMap.range_eq_top.mpr fun v => ⟨⟨0, v, 0⟩, rfl⟩
  have h := LinearMap.finrank_range_add_finrank_ker pv
  rw [hsurj, finrank_top, finrank_TA, Module.finrank_fin_fun] at h
  have := Submodule.finrank_mono ker_pv_le_center
  rw [Subalgebra.finrank_toSubmodule] at this
  omega

/-- The generators. -/
def g (i : Fin 4) : TA := ⟨0, Pi.single i 1, 0⟩

/-- Six commutators of generators. -/
def comm (k : Fin 6) : TA :=
  let p : Fin 6 → Fin 4 × Fin 4 := ![(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]
  g (p k).1 * g (p k).2 - g (p k).2 * g (p k).1

lemma comm_li : LinearIndependent ℚ comm := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have h := fun i j => congrArg (fun x : TA => x.w i j) hc
  simp [Fin.sum_univ_six, comm, g, Pi.single_apply] at h
  intro k
  fin_cases k
  · simpa using h 0 1
  · simpa using h 0 2
  · simpa using h 0 3
  · simpa using h 1 2
  · simpa using h 1 3
  · simpa using h 2 3

end TA

end OMA.Mo355624

open OMA.Mo355624 OMA.Mo355624.TA Module in
theorem OMA.solution : type_of% @OMA.S_mo_355624.main := by
  intro h
  have h1 := h ℚ TA
  set C := Submodule.span ℚ {x : TA | ∃ a b : TA, x = a * b - b * a}
  have hsub : Submodule.span ℚ (Set.range comm) ≤ C :=
    Submodule.span_mono (by rintro _ ⟨k, rfl⟩; exact ⟨_, _, rfl⟩)
  have h6 : finrank ℚ (Submodule.span ℚ (Set.range comm)) = 6 := by
    rw [finrank_span_eq_card comm_li]; simp
  have hC := Submodule.finrank_mono hsub
  have hq := Submodule.finrank_quotient_add_finrank C
  rw [finrank_TA] at hq
  have := finrank_center
  omega
