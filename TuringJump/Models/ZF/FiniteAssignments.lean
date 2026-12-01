module

public import TuringJump.Models.ZF.SetClosure
public import TuringJump.Models.Satisfaction.Internal

/-! Original finite assignment graphs and their actual internal collection in
transitive ZF models. Internal Choice is neither assumed nor derived. -/

@[expose] public section
namespace TuringJump.Models
open FirstOrder FirstOrder.Language

namespace FiniteAssignmentInternal

private theorem insert_mem_zf {M x y : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory) (hx : x ∈ M) (hy : y ∈ M) :
    insert x y ∈ M := by
  have hs : ({x} : ZFSet) ∈ M := by
    simpa only [ZFSet.pair_eq_singleton] using ZFSetClosure.unorderedPair_mem hM hZF hx hx
  have h := ZFSetClosure.sUnion_mem hM hZF (ZFSetClosure.unorderedPair_mem hM hZF hs hy)
  convert h using 1
  ext z
  simp only [ZFSet.mem_insert_iff,ZFSet.mem_sUnion,ZFSet.mem_singleton]
  aesop

/-- Every genuine finite assignment graph is internal under the original ZF
hypothesis; the empty graph comes from the supplied actual omega. -/
theorem graph_mem_zf {M B : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hB : B ∈ M) {n : ℕ}
    (v : Fin n → ZFSet) (hv : ∀ i, v i ∈ B) : graph v ∈ M := by
  have he : (∅ : ZFSet) ∈ M := by
    simpa only [finiteOrdinal_zero_value] using hM _ hω (finiteOrdinal_mem_omega 0)
  have H (xs : List ZFSet) (hx : ∀ z ∈ xs, z ∈ M) : xs.foldr Insert.insert (∅ : ZFSet) ∈ M := by
    induction xs with
    | nil => exact he
    | cons z xs ih =>
      exact insert_mem_zf hM hZF (hx z (by simp)) (ih (fun w hw => hx w (by simp [hw])))
  apply H
  intro z hz
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hz
  exact ZFSetClosure.pair_mem hM hZF (hM _ hω (finiteOrdinal_mem_omega i.val))
    (hM _ hB (hv i))

theorem exists_graph_container_zf {M B : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hB : B ∈ M) :
    ∃ C ∈ M, (∀ g : ZFSet, g ∈ C ↔ g ∈ M ∧ g ⊆ ZFSet.prod omega.value B) ∧
      ∀ (n : ℕ) (v : Fin n → ZFSet), (∀ i, v i ∈ B) → graph v ∈ C := by
  obtain ⟨C,hCM,hC⟩ := ZFSetClosure.internalPowerset hM hZF
    (ZFSetClosure.prod_mem hM hZF hω hB)
  refine ⟨C,hCM,?_,?_⟩
  · intro g
    exact ⟨fun hg => ⟨hM _ hCM hg,(hC g (hM _ hCM hg)).mp hg⟩,
      fun ⟨hg,hs⟩ => (hC g hg).mpr hs⟩
  · intro n v hv
    exact (hC _ (graph_mem_zf hM hZF hω hB v hv)).mpr (graph_subset v hv)

/-- One fixed original bounded Separation instance constructs the collection of
all finite assignments in the ZF carrier, without any Choice axiom. -/
theorem exists_finiteAssignment_collection_zf {M B : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hB : B ∈ M) :
    ∃ C ∈ M, ∀ g : ZFSet, g ∈ C ↔ g ∈ M ∧
      ∃ d ∈ omega.value, g ⊆ ZFSet.prod d B ∧
        ∀ x ∈ d, ∃ y ∈ B, ZFSet.pair x y ∈ g ∧
          ∀ z ∈ B, ZFSet.pair x z ∈ g → z = y := by
  obtain ⟨U,hUM,hU,_⟩ := exists_graph_container_zf hM hZF hω hB
  let P (g : ZFSet) := ∃ d ∈ omega.value, g ⊆ ZFSet.prod d B ∧
    ∀ x ∈ d, ∃ y ∈ B, ZFSet.pair x y ∈ g ∧
      ∀ z ∈ B, ZFSet.pair x z ∈ g → z = y
  let v : Fin 3 → membershipSetStructure M :=
    ![⟨⟨U⟩,hUM⟩,⟨omega,hω⟩,⟨⟨B⟩,hB⟩]
  have hs := ZFSetClosure.deltaZero_sep_mem hM hZF
    (DeltaZero.finiteAssignmentTest 1 2 3 : DeltaZero 4) v
  have hsep : ZFSet.sep P U ∈ M := by
    convert hs using 1
    ext g
    simp only [ZFSet.mem_sep,DeltaZero.satisfies_setUniverse,
      DeltaZero.satisfies_finiteAssignmentTest]
    rfl
  refine ⟨ZFSet.sep P U,hsep,fun g => ?_⟩
  rw [ZFSet.mem_sep,hU]
  constructor
  · rintro ⟨⟨hg,_⟩,hp⟩
    exact ⟨hg,hp⟩
  · rintro ⟨hg,hp⟩
    refine ⟨⟨hg,?_⟩,hp⟩
    obtain ⟨d,hd,hgd,_⟩ := hp
    intro z hz
    obtain ⟨x,hx,y,hy,rfl⟩ := ZFSet.mem_prod.mp (hgd hz)
    exact ZFSet.mem_prod.mpr ⟨x,(ZFSet.isOrdinal_toZFSet _).isTransitive d hd hx,y,hy,rfl⟩

end FiniteAssignmentInternal

namespace SetSatisfaction

/-- Same original assignmentCode, proved internal from ZF alone. -/
theorem assignmentCode_mem_zf {M B : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hB : B ∈ M) {n : ℕ} (v : Fin n → B) :
    assignmentCode B v ∈ M := by
  rw [assignmentCode_eq_graph]
  exact FiniteAssignmentInternal.graph_mem_zf hM hZF hω hB _ (fun i => (v i).property)

theorem exists_internal_assignment_collection_zf {M B : ZFSet} (hM : M.IsTransitive)
    (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hB : B ∈ M) :
    ∃ C ∈ M, (∀ g : ZFSet, g ∈ C ↔ g ∈ M ∧
      ∃ d ∈ omega.value, g ⊆ ZFSet.prod d B ∧
        ∀ x ∈ d, ∃ y ∈ B, ZFSet.pair x y ∈ g ∧
          ∀ z ∈ B, ZFSet.pair x z ∈ g → z = y) ∧
      ∀ (n : ℕ) (v : Fin n → B), assignmentCode B v ∈ C := by
  obtain ⟨C,hCM,hC⟩ := FiniteAssignmentInternal.exists_finiteAssignment_collection_zf hM hZF hω hB
  refine ⟨C,hCM,hC,?_⟩
  intro n v
  apply (hC _).mpr
  refine ⟨assignmentCode_mem_zf hM hZF hω hB v,(finiteOrdinal n).value,finiteOrdinal_mem_omega n,?_⟩
  rw [assignmentCode_eq_graph]
  exact FiniteAssignmentInternal.graph_assignmentOn _ (fun i => (v i).property)

/-- The actual range of all finite assignments is an internal set under ZF;
there is no internal Choice or countability premise on B. -/
theorem exists_exact_internal_assignment_collection_zf {M B : ZFSet}
    (hM : M.IsTransitive) (hZF : membershipSetStructure M ⊨ membershipZFTheory)
    (hω : omega.value ∈ M) (hB : B ∈ M) :
    ∃ C ∈ M, ∀ g : ZFSet, g ∈ C ↔
      ∃ (n : ℕ) (v : Fin n → B), g = assignmentCode B v := by
  obtain ⟨C,hCM,hC,hcodes⟩ := exists_internal_assignment_collection_zf hM hZF hω hB
  refine ⟨C,hCM,fun g => ?_⟩
  constructor
  · intro hg
    obtain ⟨_,d,hd,hgraph⟩ := (hC g).mp hg
    obtain ⟨n,hn⟩ := (mem_omega_iff ⟨d⟩).mp hd
    have he : (finiteOrdinal n).value = d := congrArg SetUniverse.value hn
    obtain ⟨v,hv⟩ := eq_assignmentCode_of_graph (he ▸ hgraph)
    exact ⟨n,v,hv⟩
  · rintro ⟨n,v,rfl⟩
    exact hcodes n v

end SetSatisfaction
end TuringJump.Models
