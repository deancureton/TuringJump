module

public import TuringJump.Models.Membership.Theory

/-! # Faithful real traces in actual countable membership models -/

@[expose] public section
namespace TuringJump.Models
open FirstOrder FirstOrder.Language

/-- The actual ZFC set coding a classical subset of the standard omega. -/
noncomputable def realSet (X : Set ℕ) : ZFSet :=
  ZFSet.sep (fun x => ∃ n ∈ X, (finiteOrdinal n).value = x) omega.value

theorem realSet_subset_omega (X : Set ℕ) : realSet X ⊆ omega.value :=
  fun _ h => (ZFSet.mem_sep.mp h).1

theorem finiteOrdinal_mem_realSet (X : Set ℕ) (n : ℕ) :
    (finiteOrdinal n).value ∈ realSet X ↔ n ∈ X := by
  rw [realSet,ZFSet.mem_sep]
  constructor
  · rintro ⟨_,m,hm,he⟩
    have hmn : m = n := finiteOrdinal_injective (SetUniverse.ext he)
    exact hmn ▸ hm
  · intro hn
    exact ⟨finiteOrdinal_mem_omega n,n,hn,rfl⟩

def setTrace (x : ZFSet) : Set ℕ := {n | (finiteOrdinal n).value ∈ x}

@[simp] theorem setTrace_realSet (X : Set ℕ) : setTrace (realSet X) = X := by
  ext n
  exact finiteOrdinal_mem_realSet X n

theorem setTrace_injective_on :
    Set.InjOn setTrace {x : ZFSet | x ⊆ omega.value} := by
  intro x hx y hy hxy
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    obtain ⟨n,hn⟩ := (mem_omega_iff ⟨z⟩).mp (hx hz)
    have he : (finiteOrdinal n).value = z := congrArg SetUniverse.value hn
    rw [← he] at hz ⊢
    exact Set.ext_iff.mp hxy n |>.mp hz
  · intro hz
    obtain ⟨n,hn⟩ := (mem_omega_iff ⟨z⟩).mp (hy hz)
    have he : (finiteOrdinal n).value = z := congrArg SetUniverse.value hn
    rw [← he] at hz ⊢
    exact Set.ext_iff.mp hxy n |>.mpr hz

theorem realSet_setTrace (x : ZFSet) (hx : x ⊆ omega.value) :
    realSet (setTrace x) = x :=
  setTrace_injective_on (realSet_subset_omega _) hx (setTrace_realSet _)

/-- An internal real is an actual submodel element lying below omega. -/
def InternalReal (S : membershipLanguage.ElementarySubstructure SetUniverse) :=
  {x : S // x.val.value ⊆ omega.value}

instance internalRealCountable (S : membershipLanguage.ElementarySubstructure SetUniverse)
    [Countable S] : Countable (InternalReal S) :=
  inferInstanceAs (Countable {x : S // x.val.value ⊆ omega.value})

def realTrace {S : membershipLanguage.ElementarySubstructure SetUniverse}
    (x : InternalReal S) : Set ℕ := setTrace x.val.val.value


theorem realTraces_countable (S : membershipLanguage.ElementarySubstructure SetUniverse)
    [Countable S] : (Set.range (realTrace (S := S))).Countable :=
  Set.countable_range _

noncomputable def subsetFormula {α : Type} (x y : α) : membershipLanguage.Formula α :=
  ((memFormula (Sum.inr ()) (Sum.inl x)).imp
    (memFormula (Sum.inr ()) (Sum.inl y))).iAlls Unit

theorem realize_subsetFormula {α : Type} (x y : α) (w : α → SetUniverse) :
    (subsetFormula x y).Realize w ↔ (w x).value ⊆ (w y).value := by
  simp only [subsetFormula,Formula.realize_iAlls,Formula.realize_imp,realize_memFormula]
  constructor
  · intro h z hz
    exact h (fun _ => ⟨z⟩) hz
  · intro h z hz
    exact h hz


theorem emptyReal_mem_of_omega_mem {M : ZFSet} (hM : M.IsTransitive) (hw : omega.value ∈ M) :
    realSet ∅ ∈ M := by
  have he : realSet ∅ = (finiteOrdinal 0).value := by
    ext z
    simp [realSet, finiteOrdinal]
  exact he ▸ hM _ hw (finiteOrdinal_mem_omega 0)

theorem finiteOrdinal_mem_of_omega_mem {N : ZFSet} (hN : N.IsTransitive)
    (hw : omega.value ∈ N) (n : ℕ) : (finiteOrdinal n).value ∈ N :=
  hN _ hw (finiteOrdinal_mem_omega n)

end TuringJump.Models
