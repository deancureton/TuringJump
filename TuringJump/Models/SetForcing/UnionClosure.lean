module

public import TuringJump.Models.SetForcing.UnionName
public import TuringJump.Models.SetForcing.ClauseFormula

/-! Native union-name closure for arbitrary set-coded preorders. -/
@[expose] public section
namespace TuringJump.Models
open FirstOrder FirstOrder.Language
namespace DeltaZero
/-- Parameters: sigma, U2 sigma, U5 sigma, conditions, order table, universe, z.
Witnesses appended in order: rho, r, tau, p, q. -/
def unionCandidate : DeltaZero 7 :=
  .existsMem 2 (.existsMem 3 (.existsMem 1 (.existsMem 3 (.existsMem 3
    (.and (.orderedPairTest 6 7 8)
      (.and (.pairMemTest 0 9 10)
        (.and (.pairMemTest 9 7 11)
          (.and (.pairMemTest 4 8 10) (.pairMemTest 4 8 11)))))))))

theorem satisfies_unionCandidate (v : Fin 7 → ZFSet) :
    unionCandidate.Satisfies (· ∈ ·) v ↔
      ∃ rho ∈ v 2, ∃ r ∈ v 3, ∃ tau ∈ v 1, ∃ p ∈ v 3, ∃ q ∈ v 3,
        v 6 = ZFSet.pair rho r ∧ ZFSet.pair tau p ∈ v 0 ∧
        ZFSet.pair rho q ∈ tau ∧ ZFSet.pair r p ∈ v 4 ∧
        ZFSet.pair r q ∈ v 4 := by
  simp [unionCandidate, DeltaZero.satisfies_existsMem, DeltaZero.Satisfies,
    DeltaZero.satisfies_orderedPairTest, DeltaZero.satisfies_pairMemTest,
    Fin.snoc]
  rfl


end DeltaZero
namespace SetForcing
variable {P : ZFSet} [Preorder (CodedCondition P)]

private def unions : ℕ → ZFSet → ZFSet
  | 0, a => a
  | n+1, a => ZFSet.sUnion (unions n a)

private theorem unions_mem {M : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipTheory) {a : ZFSet} (ha : a ∈ M)
    (n : ℕ) : unions n a ∈ M := by
  induction n with
  | zero => exact ha
  | succ n ih => exact transitiveModel_sUnion_mem hM ht ih

private theorem child_bound {a x p : ZFSet} (h : ZFSet.pair x p ∈ a) :
    x ∈ unions 2 a := by
  apply ZFSet.mem_sUnion.mpr
  refine ⟨{x}, ZFSet.mem_sUnion.mpr ⟨ZFSet.pair x p, h, ?_⟩, by simp⟩
  simp [ZFSet.pair]

private theorem grandchild_bound {a t p x q : ZFSet}
    (h : ZFSet.pair t p ∈ a) (h' : ZFSet.pair x q ∈ t) : x ∈ unions 5 a := by
  have ht := child_bound h
  have hs : ZFSet.pair x q ∈ unions 3 a := ZFSet.mem_sUnion.mpr ⟨t, ht, h'⟩
  exact child_bound hs

/-- The actual constructor belongs to every original transitive ground model
containing the condition set and its actual forcing order table. -/
theorem codedUnionName_mem {M : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipTheory)
    (hP : P ∈ M) (hOrder : (forcingOrderTable (P := P)) ∈ M)
    {sigma : ZFSet} (hSigma : sigma ∈ M) : codedUnionName (P := P) sigma ∈ M := by
  let U := ZFSet.prod (unions 5 sigma) P
  have hU : U ∈ M := transitiveModel_prod_mem hM ht (unions_mem hM ht hSigma 5) hP
  let v : Fin 6 → membershipSetStructure M :=
    ![⟨⟨sigma⟩, hSigma⟩, ⟨⟨unions 2 sigma⟩, unions_mem hM ht hSigma 2⟩,
      ⟨⟨unions 5 sigma⟩, unions_mem hM ht hSigma 5⟩, ⟨⟨P⟩, hP⟩,
      ⟨⟨(forcingOrderTable (P := P))⟩, hOrder⟩, ⟨⟨U⟩, hU⟩]
  have hsep := transitiveModel_deltaZero_sep_mem hM ht DeltaZero.unionCandidate v 5
  have he : ZFSet.sep (fun z => DeltaZero.unionCandidate.Satisfies
      (fun x y : SetUniverse => x.value ∈ y.value)
      (Fin.snoc (fun i => (v i).val) ⟨z⟩)) U = codedUnionName (P := P) sigma := by
    ext z
    rw [ZFSet.mem_sep, DeltaZero.satisfies_setUniverse, DeltaZero.satisfies_unionCandidate]
    change (z ∈ U ∧ ∃ rho ∈ unions 5 sigma, ∃ r ∈ P,
      ∃ tau ∈ unions 2 sigma, ∃ p ∈ P, ∃ q ∈ P,
      z = ZFSet.pair rho r ∧ ZFSet.pair tau p ∈ sigma ∧ ZFSet.pair rho q ∈ tau ∧
      ZFSet.pair r p ∈ (forcingOrderTable (P := P)) ∧ ZFSet.pair r q ∈ (forcingOrderTable (P := P))) ↔ _
    constructor
    · rintro ⟨_, rho, _, r, hr, tau, _, p, hp, q, hq, rfl, htp, hrq, hrp, hrq'⟩
      exact (pair_mem_codedUnionName (P := P) sigma rho r).mpr
        ⟨tau, ⟨p,hp⟩, ⟨q,hq⟩, ⟨r,hr⟩, htp, hrq, rfl,
          (pair_mem_forcingOrderTable _ _).mp hrp,
          (pair_mem_forcingOrderTable _ _).mp hrq'⟩
    · intro hz
      obtain ⟨i, rfl⟩ := ZFSet.mem_range.mp hz
      let rho := codedEntryChild i.2.1
      let r := i.2.2.val.val
      have hz : ZFSet.pair rho r ∈ codedUnionName (P := P) sigma :=
        ZFSet.mem_range.mpr ⟨i, rfl⟩
      change ZFSet.pair rho r ∈ U ∧ _
      obtain ⟨tau,p,q,s,htp,hrq,hs,hsp,hsq⟩ :=
        (pair_mem_codedUnionName (P := P) sigma rho r).mp hz
      rw [← hs]
      have hb := grandchild_bound htp hrq
      exact ⟨ZFSet.mem_prod.mpr ⟨rho,hb,s.val,s.mem,rfl⟩,
        rho,hb,s.val,s.mem,tau,child_bound htp,p.val,p.mem,q.val,q.mem,congrArg (ZFSet.pair rho) hs.symm,
        htp,hrq,(pair_mem_forcingOrderTable _ _).mpr hsp,
        (pair_mem_forcingOrderTable _ _).mpr hsq⟩
  exact he ▸ hsep

end SetForcing
end TuringJump.Models
