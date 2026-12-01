module

public import TuringJump.Coding.Index.RelationDecision
public import TuringJump.Computability.ComputableSuccessorNames
public import TuringJump.Coding.Arithmetic.Recognition

/-! Actual fifth-jump-computable names for any bounded standard successor
domain, obtained by iterated guarded least search. -/

@[expose] public section
namespace TuringJump.Coding

open ClassicalDegree OrderLanguage


/-- Actual numeric names for any original standard successor domain.
The external equivalence need not be effective. Invalid numeric names are
excluded by the total-binary guards in the searched relation. -/
theorem exists_computable_standard_names (Y : Set ℕ)
    (domain : RelationCode 1) (successor : RelationCode 2)
    (hD : ∀ j, domain j ≤ ofSet Y) (hS : ∀ j, successor j ≤ ofSet Y)
    (e : ℕ ≃ DecodedDomain domain)
    (hs : ∀ m n, decodedBinary successor (e m).1 (e n).1 ↔ n = m+1) :
    ∃ names : ℕ → ℕ, ComputableIn {oracle (jumpOracle 5 Y)} names ∧
      (∀ n, TotalBinary Y (names n)) ∧
      ∀ n, rawIndexDegree Y (names n) = (e n).1 := by
  classical
  obtain ⟨dD,hdD,htD⟩ := exists_fifthJump_relation_decider Y 1 domain hD
  obtain ⟨dS,hdS,htS⟩ := exists_fifthJump_relation_decider Y 2 successor hS
  let R : ℕ × ℕ → Bool := fun p => dD (fun _ => p.2) &&
    dS (fun i => if i = 0 then p.1 else p.2)
  have hR : ComputableIn {oracle (jumpOracle 5 Y)} R := by
    have h₁ : Primrec (fun p : ℕ × ℕ => fun _ : Fin 1 => p.2) :=
      Primrec.fin_curry.mpr (Primrec.snd.comp .fst)
    have h₂ : Primrec (fun p : ℕ × ℕ => fun i : Fin 2 => if i=0 then p.1 else p.2) := by
      apply Primrec.fin_curry.mpr
      exact Primrec.ite (Primrec.eq.comp .snd (.const 0))
        (Primrec.fst.comp .fst) (Primrec.snd.comp .fst)
    exact computableIn_bool_and (computableIn_comp_general hdD h₁.computableIn)
      (computableIn_comp_general hdS h₂.computableIn)
  have R_truth (i j : ℕ) : R (i,j) = true ↔
      TotalBinary Y i ∧ TotalBinary Y j ∧
      decodedUnary domain (rawIndexDegree Y j) ∧
      decodedBinary successor (rawIndexDegree Y i) (rawIndexDegree Y j) := by
    simp only [R,Bool.and_eq_true_iff,htD,htS]
    have hsingle : (∀ k : Fin 1, TotalBinary Y ((fun _ => j) k)) ↔ TotalBinary Y j := by simp
    have hdouble : (∀ k : Fin 2, TotalBinary Y ((fun k => if k=0 then i else j) k)) ↔
        TotalBinary Y i ∧ TotalBinary Y j := by simp [Fin.forall_fin_two]
    rw [hsingle,hdouble]
    simp only [apply_ite]
    change (TotalBinary Y j ∧ decodedUnary domain (rawIndexDegree Y j)) ∧
      ((TotalBinary Y i ∧ TotalBinary Y j) ∧
        decodedBinary successor (rawIndexDegree Y i) (rawIndexDegree Y j)) ↔ _
    tauto
  have hind (n : ℕ) : ∃ i : ℕ, TotalBinary Y i ∧ rawIndexDegree Y i = (e n).1 := by
    have hb : (e n).1 ≤ ofSet Y := le_trans
      (decodedRelation_bound 1 domain (fun _ => (e n).1) (e n).2 0) (hD _)
    obtain ⟨i,hi⟩ := indexDegree_surjective Y ⟨(e n).1,hb⟩
    exact ⟨i.val,i.property,congrArg Subtype.val hi⟩
  let f : ℕ → Bool × ClassicalDegree := fun n => (true,(e n).1)
  let d : ℕ → Bool × ClassicalDegree := fun i =>
    (decide (TotalBinary Y i),rawIndexDegree Y i)
  have deq (i n : ℕ) : d i = f n ↔ TotalBinary Y i ∧ rawIndexDegree Y i = (e n).1 := by
    simp [d,f,Prod.mk.injEq]
  obtain ⟨i₀,hi₀,he₀⟩ := hind 0
  have ready : ∀ n i, d i = f n → ∃ j, R (i,j) = true := by
    intro n i hi
    obtain ⟨hgi,hei⟩ := (deq i n).mp hi
    obtain ⟨j,hgj,hej⟩ := hind (n+1)
    refine ⟨j,(R_truth i j).mpr ⟨hgi,hgj,?_,?_⟩⟩
    · simpa only [hej] using (e (n+1)).2
    · rw [hei,hej]
      exact (hs n (n+1)).mpr rfl
  have sound : ∀ n i j, d i = f n → R (i,j) = true → d j = f (n+1) := by
    intro n i j hi hij
    obtain ⟨_,hei⟩ := (deq i n).mp hi
    obtain ⟨_,hgj,hdom,hsucc⟩ := (R_truth i j).mp hij
    let m := e.symm ⟨rawIndexDegree Y j,hdom⟩
    have hem : (e m).1 = rawIndexDegree Y j := congrArg Subtype.val (e.apply_symm_apply _)
    have hm : m = n+1 := (hs n m).mp (by simpa only [hei,hem] using hsucc)
    exact (deq j (n+1)).mpr ⟨hgj,by rw [← hem,hm]⟩
  obtain ⟨names,hnames,_,_,hdegree⟩ := exists_computable_successor_names hR f d i₀
    ((deq i₀ 0).mpr ⟨hi₀,he₀⟩) ready sound
  have hnames_guard (n : ℕ) := ((deq (names n) n).mp (hdegree n)).1
  have hnames_degree (n : ℕ) := ((deq (names n) n).mp (hdegree n)).2
  exact ⟨names,hnames,hnames_guard,hnames_degree⟩

end TuringJump.Coding
