module

public import TuringJump.Coding.Binary.PrefixRequirements

/-! Adding any prescribed finite prefix preserves the original classical set
degree. Both reductions use actual characteristic-oracle computations. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding.BinaryGeneric

theorem prependSet_reducible (p : List Bool) (X : Set ℕ) :
    SetReducible (prependSet p X) X := by
  have hb : Primrec (fun n : ℕ => p.getD n false) :=
    (Primrec.list_getD false).comp (Primrec.const p) Primrec.id
  have hv : Primrec (fun n : ℕ => bif p.getD n false then (1 : ℕ) else 0) :=
    Primrec.cond hb (Primrec.const 1) (Primrec.const 0)
  have hs : Primrec (fun n : ℕ => n-p.length) := Primrec.nat_sub.comp .id (.const p.length)
  have ht := computableIn_comp_general (SetReducible.refl X) hs.computableIn
  have hl : Primrec (fun n : ℕ => decide (n < p.length)) :=
    Primrec.nat_lt.decide.comp .id (.const p.length)
  apply (computableIn_cond_general hl.computableIn hv.computableIn ht).of_eq
  intro n
  classical
  by_cases hn : n < p.length
  · cases he : p[n] <;> simp [oracle,characteristic,prependSet,hn,he]
  · by_cases hm : n-p.length ∈ X <;> simp [oracle,characteristic,prependSet,hn,setReal,hm]


theorem reducible_prependSet (p : List Bool) (X : Set ℕ) :
    SetReducible X (prependSet p X) := by
  have ha : Primrec (fun n : ℕ => p.length+n) := Primrec.nat_add.comp (.const p.length) .id
  apply (computableIn_comp_general (SetReducible.refl (prependSet p X)) ha.computableIn).of_eq
  intro n
  classical
  simp [oracle,characteristic,prependSet,setReal]

theorem prependSet_equivalent (p : List Bool) (X : Set ℕ) :
    SetEquivalent (prependSet p X) X := ⟨prependSet_reducible p X,reducible_prependSet p X⟩

@[simp] theorem ofSet_prependSet (p : List Bool) (X : Set ℕ) :
    ClassicalDegree.ofSet (prependSet p X) = ClassicalDegree.ofSet X :=
  (ClassicalDegree.ofSet_eq_iff _ _).mpr (prependSet_equivalent p X)

end TuringJump.Coding.BinaryGeneric
