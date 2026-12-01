module

public import TuringJump.Models.ForcingNames.RelabelEval
public import TuringJump.Models.SetForcing.UnionName
public import TuringJump.Models.DefinableHierarchy.RealSeed

/-! Actual indexed family and real-seed names, with exact valuations and name
transport. These constructors do not assert their membership in a ground model. -/

@[expose] public section
namespace TuringJump.Models
universe u v

/-- A family of names, all admitted by the same condition label. -/
noncomputable def codedFamilyName {α : Type v} [Small.{u} α]
    (top : ZFSet.{u}) (f : α → ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.range fun i => ZFSet.pair (f i) top

theorem mem_codedFamilyName {α : Type v} [Small.{u} α]
    (top : ZFSet.{u}) (f : α → ZFSet.{u}) (z : ZFSet.{u}) :
    z ∈ codedFamilyName top f ↔ ∃ i, ZFSet.pair (f i) top = z :=
  ZFSet.mem_range

theorem codedNameEval_codedFamilyName {α : Type v} [Small.{u} α]
    (G : Set ZFSet.{u}) (top : ZFSet.{u}) (htop : top ∈ G) (f : α → ZFSet.{u}) :
    codedNameEval G (codedFamilyName top f) = ZFSet.range (codedNameEval G ∘ f) := by
  apply ZFSet.ext
  intro x
  rw [mem_codedNameEval,ZFSet.mem_range]
  constructor
  · rintro ⟨ρ,p,hp,_,he⟩
    obtain ⟨i,hi⟩ := (mem_codedFamilyName top f _).mp hp
    obtain ⟨hr,hq⟩ := ZFSet.pair_inj.mp hi
    exact ⟨i,by simpa only [Function.comp_apply,hr] using he⟩
  · rintro ⟨i,hi⟩
    exact ⟨f i,top,(mem_codedFamilyName top f _).mpr ⟨i,rfl⟩,htop,hi⟩


/-- Insert an actual new child at one label into any original raw name. -/
noncomputable def codedInsertName (top σ τ : ZFSet.{u}) : ZFSet.{u} :=
  insert (ZFSet.pair σ top) τ

theorem codedNameEval_codedInsertName (G : Set ZFSet.{u}) (top σ τ : ZFSet.{u})
    (htop : top ∈ G) :
    codedNameEval G (codedInsertName top σ τ) = insert (codedNameEval G σ) (codedNameEval G τ) := by
  apply ZFSet.ext
  intro x
  rw [mem_codedNameEval,ZFSet.mem_insert_iff]
  constructor
  · rintro ⟨ρ,p,hp,hpG,he⟩
    rcases ZFSet.mem_insert_iff.mp hp with hp | hp
    · obtain ⟨rfl,rfl⟩ := ZFSet.pair_inj.mp hp
      exact Or.inl he.symm
    · exact Or.inr ((mem_codedNameEval G τ x).mpr ⟨ρ,p,hp,hpG,he⟩)
  · rintro (rfl | hx)
    · exact ⟨σ,top,by simp [codedInsertName],htop,rfl⟩
    · obtain ⟨ρ,p,hp,hpG,he⟩ := (mem_codedNameEval G τ x).mp hx
      exact ⟨ρ,p,ZFSet.mem_insert_iff.mpr (Or.inr hp),hpG,he⟩

theorem codedNameEval_union (G : Set ZFSet.{u}) (σ τ : ZFSet.{u}) :
    codedNameEval G (σ ∪ τ) = codedNameEval G σ ∪ codedNameEval G τ := by
  apply ZFSet.ext
  intro x
  simp only [mem_codedNameEval,ZFSet.mem_union]
  constructor
  · rintro ⟨ρ,p,(hp | hp),hg,he⟩
    · exact Or.inl ⟨ρ,p,hp,hg,he⟩
    · exact Or.inr ⟨ρ,p,hp,hg,he⟩
  · rintro (⟨ρ,p,hp,hg,he⟩ | ⟨ρ,p,hp,hg,he⟩)
    · exact ⟨ρ,p,Or.inl hp,hg,he⟩
    · exact ⟨ρ,p,Or.inr hp,hg,he⟩


/-- The whole real collection is retained as a name object, together with omega
and all members, matching the actual transitive seed. -/
noncomputable def codedRealSeedName (top R : ZFSet) : ZFSet :=
  let w := codedCheck top omega.value
  codedInsertName top R (codedInsertName top w (R ∪ w))

theorem codedNameEval_codedRealSeedName (G : Set ZFSet) (top R : ZFSet) (htop : top ∈ G) :
    codedNameEval G (codedRealSeedName top R) =
      DefinableSubsets.realSeed (codedNameEval G R) := by
  simp only [codedRealSeedName,codedNameEval_codedInsertName G _ _ _ htop,
    codedNameEval_union,codedNameEval_codedCheck G top htop,DefinableSubsets.realSeed]


namespace SetForcing
variable {P : ZFSet} [Preorder (CodedCondition P)]

/-- The actual limit-stage union name. -/
noncomputable def codedIndexedUnionName {α : Type*} [Small.{0} α]
    (top : ZFSet) (f : α → ZFSet) : ZFSet :=
  codedUnionName (P := P) (codedFamilyName top f)

theorem codedNameEval_codedIndexedUnionName {α : Type*} [Small.{0} α]
    (F : Order.PFilter (CodedCondition P)) (top : CodedCondition P) (htop : top ∈ F)
    (f : α → ZFSet) :
    codedNameEval {p | p ∈ genericFilterSet P F} (codedIndexedUnionName (P := P) top.val f) =
      ZFSet.iUnion (fun i => codedNameEval {p | p ∈ genericFilterSet P F} (f i)) := by
  have ht : top.val ∈ genericFilterSet P F := (mem_genericFilterSet P F top.val).mpr ⟨top,htop,rfl⟩
  rw [codedIndexedUnionName,codedNameEval_codedUnionName,
    codedNameEval_codedFamilyName {p | p ∈ genericFilterSet P F} top.val ht f]
  rfl

end SetForcing
end TuringJump.Models
