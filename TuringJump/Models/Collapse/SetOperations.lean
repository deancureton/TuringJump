module

public import TuringJump.Models.Collapse.CheckNames
public import TuringJump.Models.ForcingNames.Families

/-! Actual union and insertion commute with a retained-set collapse. No
claim that every original member of a retained set is retained is used. -/

@[expose] public section
namespace TuringJump.Models
open FirstOrder

variable {S : membershipLanguage.ElementarySubstructure SetUniverse} (e : ℕ ≃ S)

theorem collapseElement_union (X Y U : S) (hU : U.val.value = X.val.value ∪ Y.val.value) :
    collapseElement e U = collapseElement e X ∪ collapseElement e Y := by
  apply ZFSet.ext
  intro z
  rw [ZFSet.mem_union]
  constructor
  · intro hz
    obtain ⟨Z,hZ,hz⟩ := (mem_collapseElement e U z).mp hz
    rw [hU,ZFSet.mem_union] at hZ
    rcases hZ with hZ | hZ
    · exact Or.inl ((mem_collapseElement e X z).mpr ⟨Z,hZ,hz⟩)
    · exact Or.inr ((mem_collapseElement e Y z).mpr ⟨Z,hZ,hz⟩)
  · rintro (hz | hz)
    · obtain ⟨Z,hZ,hz⟩ := (mem_collapseElement e X z).mp hz
      exact (mem_collapseElement e U z).mpr ⟨Z,hU.symm ▸ ZFSet.mem_union.mpr (Or.inl hZ),hz⟩
    · obtain ⟨Z,hZ,hz⟩ := (mem_collapseElement e Y z).mp hz
      exact (mem_collapseElement e U z).mpr ⟨Z,hU.symm ▸ ZFSet.mem_union.mpr (Or.inr hZ),hz⟩

theorem collapseElement_insert (X Y U : S) (hU : U.val.value = insert X.val.value Y.val.value) :
    collapseElement e U = insert (collapseElement e X) (collapseElement e Y) := by
  apply ZFSet.ext
  intro z
  rw [ZFSet.mem_insert_iff]
  constructor
  · intro hz
    obtain ⟨Z,hZ,hz⟩ := (mem_collapseElement e U z).mp hz
    rw [hU,ZFSet.mem_insert_iff] at hZ
    rcases hZ with hZ | hZ
    · have he : Z = X := Subtype.ext (SetUniverse.ext hZ)
      exact Or.inl (hz.symm.trans (congrArg (collapseElement e) he))
    · exact Or.inr ((mem_collapseElement e Y z).mpr ⟨Z,hZ,hz⟩)
  · rintro (rfl | hz)
    · exact (mem_collapseElement e U _).mpr
        ⟨X,hU.symm ▸ ZFSet.mem_insert_iff.mpr (Or.inl rfl),rfl⟩
    · obtain ⟨Z,hZ,hz⟩ := (mem_collapseElement e Y z).mp hz
      exact (mem_collapseElement e U z).mpr ⟨Z,hU.symm ▸ ZFSet.mem_insert_iff.mpr (Or.inr hZ),hz⟩

theorem collapseElement_codedInsertName (top sigma tau U : S)
    (hU : U.val.value = codedInsertName top.val.value sigma.val.value tau.val.value) :
    collapseElement e U = codedInsertName (collapseElement e top)
      (collapseElement e sigma) (collapseElement e tau) := by
  let Pair : S := ⟨⟨ZFSet.pair sigma.val.value top.val.value⟩,elementary_pair_mem S sigma top⟩
  have hi := collapseElement_insert e Pair tau U hU
  rw [collapseElement_pair e sigma top Pair rfl] at hi
  exact hi

end TuringJump.Models
