module

public import TuringJump.Coding.Standard.ComputableNames

/-! Actual joint representatives of a function on any bounded standard decoded
domain. Neither the external enumeration nor the degree-valued function is
assumed effective. Both numeric searches use the original bounded codes. -/

@[expose] public section
namespace TuringJump.Coding

open ClassicalDegree OrderLanguage

/-- A bounded exact function graph supplies the bound on its original outputs. -/
theorem decoded_function_bound (B : Set ℕ) (domain : RelationCode 1)
    (graph : RelationCode 2) (hG : ∀ j, graph j ≤ ofSet B)
    (e : ℕ ≃ DecodedDomain domain) (f : ℕ → ClassicalDegree)
    (hf : ∀ n y, decodedBinary graph (e n).1 y ↔ y = f n) (n : ℕ) :
    f n ≤ ofSet B := by
  exact le_trans (decodedRelation_bound 2 graph
    (fun i => if i = 0 then (e n).1 else f n) ((hf n (f n)).mpr rfl) 1) (hG _)

/-- One fifth-jump computation finds guarded indices for every graph output.
Totality follows from the graph's parameter bound, not an additional bound on f. -/
theorem exists_computable_function_indices (B : Set ℕ)
    (domain : RelationCode 1) (successor graph : RelationCode 2)
    (hD : ∀ j, domain j ≤ ofSet B) (hS : ∀ j, successor j ≤ ofSet B)
    (hG : ∀ j, graph j ≤ ofSet B) (e : ℕ ≃ DecodedDomain domain)
    (hs : ∀ m n, decodedBinary successor (e m).1 (e n).1 ↔ n = m+1)
    (f : ℕ → ClassicalDegree)
    (hf : ∀ n y, decodedBinary graph (e n).1 y ↔ y = f n) :
    ∃ indices : ℕ → ℕ, ComputableIn {oracle (jumpOracle 5 B)} indices ∧
      (∀ n, TotalBinary B (indices n)) ∧
      ∀ n, rawIndexDegree B (indices n) = f n := by
  classical
  obtain ⟨names,hnames,hguard,hdegree⟩ :=
    exists_computable_standard_names B domain successor hD hS e hs
  obtain ⟨d,hd,ht⟩ := exists_fifthJump_relation_decider B 2 graph hG
  let test : ℕ × ℕ → Bool := fun p =>
    d (fun i => if i = 0 then names p.1 else p.2)
  have hinput : ComputableIn {oracle (jumpOracle 5 B)}
      (fun p : ℕ × ℕ => fun i : Fin 2 => if i = 0 then names p.1 else p.2) := by
    have htuple : Primrec (fun p : ℕ × ℕ => fun i : Fin 2 =>
        if i = 0 then p.1 else p.2) := by
      apply Primrec.fin_curry.mpr
      exact Primrec.ite (Primrec.eq.comp .snd (.const 0))
        (Primrec.fst.comp .fst) (Primrec.snd.comp .fst)
    exact computableIn_comp_general
      (f := fun p : ℕ × ℕ => fun i : Fin 2 => if i = 0 then p.1 else p.2)
      (g := fun p : ℕ × ℕ => (names p.1, p.2)) htuple.computableIn
      (computableIn_pair_general (computableIn_comp_general hnames Primrec.fst.computableIn)
        Primrec.snd.computableIn)
  have htest : ComputableIn {oracle (jumpOracle 5 B)} test :=
    computableIn_comp_general hd hinput
  have truth (n j : ℕ) : test (n,j) = true ↔
      TotalBinary B j ∧ rawIndexDegree B j = f n := by
    dsimp only [test]
    rw [ht]
    have hg : (∀ i : Fin 2, TotalBinary B (if i = 0 then names n else j)) ↔
        TotalBinary B j := by simp [Fin.forall_fin_two,hguard n]
    rw [hg]
    simp only [apply_ite]
    change TotalBinary B j ∧
      decodedBinary graph (rawIndexDegree B (names n)) (rawIndexDegree B j) ↔ _
    rw [hdegree n,hf]
  have ready (n : ℕ) : ∃ j, test (n,j) = true := by
    obtain ⟨j,hj⟩ := indexDegree_surjective B
      ⟨f n,decoded_function_bound B domain graph hG e f hf n⟩
    exact ⟨j.val,(truth n j.val).mpr ⟨j.property,congrArg Subtype.val hj⟩⟩
  let search : ℕ → Part ℕ := fun n => Nat.rfind (fun j => Part.some (test (n,j)))
  have hsearch : RecursiveIn {oracle (jumpOracle 5 B)} search :=
    recursiveIn_rfind_general htest
  have total (n : ℕ) : (search n).Dom := by
    obtain ⟨j,hj⟩ := ready n
    exact Nat.rfind_dom.mpr ⟨j,by simpa using hj.symm,fun _ => trivial⟩
  let indices : ℕ → ℕ := fun n => (search n).get (total n)
  have heq (n) : search n = Part.some (indices n) := (Part.some_get (total n)).symm
  have hspec (n) : TotalBinary B (indices n) ∧ rawIndexDegree B (indices n) = f n := by
    apply (truth n _).mp
    have hm : indices n ∈ search n := Part.get_mem _
    simpa only [Part.mem_some_iff,eq_comm] using Nat.rfind_spec hm
  exact ⟨indices,hsearch.of_eq heq,fun n => (hspec n).1,fun n => (hspec n).2⟩

/-- Evaluate a computable family of guarded B-programs by one joint program.
The oracle bound may be larger than B; it must compute the original oracle. -/
theorem computableIn_indexedSet_family {B C : Set ℕ} (hBC : SetReducible B C)
    (indices : ℕ → ℕ) (hi : ComputableIn {oracle C} indices)
    (hg : ∀ n, TotalBinary B (indices n)) :
    ComputableIn {oracle C}
      (fun p : ℕ × ℕ => characteristic (indexedSet B (indices p.1)) p.2) := by
  have heval : RecursiveIn {oracle B}
      (fun p : ℕ => RelativeCode.evalNat (oracle B) p.unpair.1 p.unpair.2) :=
    RecursiveIn.iff_nat.mpr (RelativeCode.evalNat_recursiveIn_uniform (oracle B) (oracle_dom B))
  have hevalC := recursiveIn_of_setReducible hBC heval
  have hargs : ComputableIn {oracle C} (fun p : ℕ × ℕ => Nat.pair (indices p.1) p.2) :=
    computableIn_comp_general Primrec₂.natPair.computableIn
      (computableIn_pair_general (computableIn_comp_general hi Primrec.fst.computableIn)
        Primrec.snd.computableIn)
  have hrun := recursiveIn_comp hevalC hargs
  apply hrun.of_eq
  intro p
  simp only [Nat.unpair_pair]
  rw [evalNat_eq_oracle_indexedSet B (indices p.1) (hg p.1)]
  rfl

/-- Actual uniformly fifth-jump-computed set representatives of the entire
original function. The domain may be any standard decoded successor domain. -/
theorem exists_joint_representatives_of_standard_graph (B : Set ℕ)
    (domain : RelationCode 1) (successor graph : RelationCode 2)
    (hD : ∀ j, domain j ≤ ofSet B) (hS : ∀ j, successor j ≤ ofSet B)
    (hG : ∀ j, graph j ≤ ofSet B) (e : ℕ ≃ DecodedDomain domain)
    (hs : ∀ m n, decodedBinary successor (e m).1 (e n).1 ↔ n = m+1)
    (f : ℕ → ClassicalDegree)
    (hf : ∀ n y, decodedBinary graph (e n).1 y ↔ y = f n) :
    ∃ Y : ℕ → Set ℕ,
      ComputableIn {oracle (jumpOracle 5 B)}
        (fun p : ℕ × ℕ => characteristic (Y p.1) p.2) ∧
      ∀ n, ofSet (Y n) = f n := by
  obtain ⟨indices,hi,hg,he⟩ :=
    exists_computable_function_indices B domain successor graph hD hS hG e hs f hf
  have hbase (r : ℕ) : SetReducible B (jumpOracle r B) := by
    induction r with
    | zero => exact SetReducible.refl _
    | succ r ih => exact ih.trans (setReducible_jump _)
  exact ⟨fun n => indexedSet B (indices n),
    computableIn_indexedSet_family (hbase 5) indices hi hg,he⟩

end TuringJump.Coding
