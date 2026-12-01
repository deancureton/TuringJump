module

public import TuringJump.Models.SetForcing.AtomicTables
public import TuringJump.Models.Collapse.NumeralPreservation
public import TuringJump.Models.Membership.Products

/-! Pure membership syntax for bounded atomic recursion clauses. -/
@[expose] public section
namespace TuringJump.Models.SetForcing.AtomicTables
open FirstOrder FirstOrder.Language



/-- Lookup of a nested ordered pair, using only membership-bounded witnesses. -/
def holdsTest {n} (E p σ τ : Fin n) : DeltaZero n :=
  .existsMem E (.existsMem (Fin.last n) (.existsMem (Fin.last (n+1))
    (.and (.orderedPairTest (Fin.last n).castSucc.castSucc
      p.castSucc.castSucc.castSucc (Fin.last (n+2)))
      (.orderedPairTest (Fin.last (n+2)) σ.castSucc.castSucc.castSucc
        τ.castSucc.castSucc.castSucc))))

theorem satisfies_holdsTest {n} (E p σ τ : Fin n) (v : Fin n → ZFSet) :
    (holdsTest E p σ τ).Satisfies (· ∈ ·) v ↔ Holds (v E) (v p) (v σ) (v τ) := by
  simp only [holdsTest, DeltaZero.satisfies_existsMem, DeltaZero.Satisfies,
    DeltaZero.satisfies_orderedPairTest, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨z, hz, u, _, d, _, he, rfl⟩
    simpa only [Holds, ← he] using hz
  · intro h
    refine ⟨ZFSet.pair (v p) (ZFSet.pair (v σ) (v τ)), h,
      {v p, ZFSet.pair (v σ) (v τ)}, ?_, ZFSet.pair (v σ) (v τ), by simp, rfl, rfl⟩
    simp [ZFSet.pair]

/-- Literal membership clause with the child witness bounded by A. -/
def memClauseTest {n} (A P O E p σ τ : Fin n) : DeltaZero n :=
  .allMem P (DeltaZero.impTest (.pairMemTest O.castSucc (Fin.last n) p.castSucc)
    (.existsMem P.castSucc (.and (.pairMemTest O.castSucc.castSucc (Fin.last (n+1)) (Fin.last n).castSucc)
      (.existsMem A.castSucc.castSucc (.existsMem P.castSucc.castSucc.castSucc
        (.and (.pairMemTest τ.castSucc.castSucc.castSucc.castSucc (Fin.last (n+2)).castSucc (Fin.last (n+3)))
          (.and (.pairMemTest O.castSucc.castSucc.castSucc.castSucc (Fin.last (n+1)).castSucc.castSucc (Fin.last (n+3)))
            (holdsTest E.castSucc.castSucc.castSucc.castSucc (Fin.last (n+1)).castSucc.castSucc σ.castSucc.castSucc.castSucc.castSucc (Fin.last (n+2)).castSucc))))))))

/-- One side of equality, with the active child bounded by A. -/
def eqSideTest {n} (A P O T p σ τ : Fin n) : DeltaZero n :=
  .allMem A (.allMem P.castSucc (DeltaZero.impTest (.pairMemTest σ.castSucc.castSucc (Fin.last n).castSucc (Fin.last (n+1)))
    (.allMem P.castSucc.castSucc (DeltaZero.impTest (.pairMemTest O.castSucc.castSucc.castSucc (Fin.last (n+2)) p.castSucc.castSucc.castSucc)
      (DeltaZero.impTest (.pairMemTest O.castSucc.castSucc.castSucc (Fin.last (n+2)) (Fin.last (n+1)).castSucc)
        (holdsTest T.castSucc.castSucc.castSucc (Fin.last (n+2)) (Fin.last n).castSucc.castSucc τ.castSucc.castSucc.castSucc))))))

def eqClauseTest {n} (A P O T p σ τ : Fin n) : DeltaZero n :=
  .and (eqSideTest A P O T p σ τ) (eqSideTest A P O T p τ σ)

theorem satisfies_memClauseTest {n} (A P O E p σ τ : Fin n) (v : Fin n → ZFSet) :
    (memClauseTest A P O E p σ τ).Satisfies (· ∈ ·) v ↔
    ∀ q ∈ v P, ZFSet.pair q (v p) ∈ v O →
      ∃ s ∈ v P, ZFSet.pair s q ∈ v O ∧ ∃ ρ ∈ v A,
        ∃ r ∈ v P, ZFSet.pair ρ r ∈ v τ ∧ ZFSet.pair s r ∈ v O ∧
          Holds (v E) s (v σ) ρ := by
  simp only [memClauseTest, DeltaZero.Satisfies, DeltaZero.satisfies_impTest,
    DeltaZero.satisfies_existsMem, DeltaZero.satisfies_pairMemTest,
    satisfies_holdsTest, Fin.snoc_last, Fin.snoc_castSucc]

theorem satisfies_eqSideTest {n} (A P O T p σ τ : Fin n) (v : Fin n → ZFSet) :
    (eqSideTest A P O T p σ τ).Satisfies (· ∈ ·) v ↔
    ∀ ρ ∈ v A, ∀ r ∈ v P, ZFSet.pair ρ r ∈ v σ →
      ∀ q ∈ v P, ZFSet.pair q (v p) ∈ v O → ZFSet.pair q r ∈ v O →
        Holds (v T) q ρ (v τ) := by
  simp only [eqSideTest, DeltaZero.Satisfies, DeltaZero.satisfies_impTest,
    DeltaZero.satisfies_pairMemTest, satisfies_holdsTest,
    Fin.snoc_last, Fin.snoc_castSucc]


variable {P : ZFSet} [Preorder (CodedCondition P)]

/-- Exact external interpretation; the bound retains every raw active child. -/
theorem memClauseTest_iff {A O E σ τ : ZFSet} (hA : A.IsTransitive)
    (hτ : τ ∈ A) (hO : ∀ p q : CodedCondition P,
      ZFSet.pair p.val q.val ∈ O ↔ p ≤ q) (p : CodedCondition P) :
    (memClauseTest 0 4 5 6 1 2 3).Satisfies (· ∈ ·) ![A,p.val,σ,τ,P,O,E] ↔
      MemClause E p σ τ := by
  rw [satisfies_memClauseTest]
  simp only [Matrix.cons_val_zero]
  constructor
  · intro h q hq
    obtain ⟨s, hs, hsq, ρ, _, r, hr, hρ, hsr, he⟩ := h q.val q.mem ((hO q p).mpr hq)
    exact ⟨⟨s, hs⟩, (hO ⟨s, hs⟩ q).mp hsq, ρ, ⟨r, hr⟩, hρ,
      (hO ⟨s, hs⟩ ⟨r, hr⟩).mp hsr, he⟩
  · intro h q hq hqp
    obtain ⟨s, hs, ρ, r, hρ, hsr, he⟩ := h ⟨q, hq⟩ ((hO ⟨q,hq⟩ p).mp hqp)
    exact ⟨s.val, s.mem, (hO s ⟨q,hq⟩).mpr hs, ρ,
      codeSubname_mem_of_transitive hA hτ ⟨r.val,hρ⟩,
      r.val, r.mem, hρ, (hO s r).mpr hsr, he⟩

theorem eqSideTest_iff {A O T σ τ : ZFSet} (hA : A.IsTransitive)
    (hσ : σ ∈ A) (hO : ∀ p q : CodedCondition P,
      ZFSet.pair p.val q.val ∈ O ↔ p ≤ q) (p : CodedCondition P) :
    (eqSideTest 0 4 5 6 1 2 3).Satisfies (· ∈ ·) ![A,p.val,σ,τ,P,O,T] ↔
      ∀ ρ, ∀ r : CodedCondition P, ZFSet.pair ρ r.val ∈ σ →
        ∀ q, q ≤ p → q ≤ r → Holds T q.val ρ τ := by
  rw [satisfies_eqSideTest]
  simp only [Matrix.cons_val_zero]
  constructor
  · intro h ρ r hr q hqp hqr
    exact h ρ (codeSubname_mem_of_transitive hA hσ ⟨r.val,hr⟩) r.val r.mem hr
      q.val q.mem ((hO q p).mpr hqp) ((hO q r).mpr hqr)
  · intro h ρ _ r hr hρ q hq hqp hqr
    exact h ρ ⟨r,hr⟩ hρ ⟨q,hq⟩ ((hO ⟨q,hq⟩ p).mp hqp)
      ((hO ⟨q,hq⟩ ⟨r,hr⟩).mp hqr)

/-- All seven slots are original set parameters; no forcing predicate occurs. -/
def pointMemTest : DeltaZero 7 := memClauseTest 0 4 5 6 1 2 3
def pointEqTest : DeltaZero 7 := eqClauseTest 0 4 5 6 1 2 3

/-- Formula view of a literal bounded test. -/
def testFormula {n} (d : DeltaZero n) : membershipLanguage.Formula (Fin n) :=
  d.compile.toFormula.relabel (Sum.elim Empty.elim id)

def pointMemFormula : membershipLanguage.Formula (Fin 7) := testFormula pointMemTest
def pointEqFormula : membershipLanguage.Formula (Fin 7) := testFormula pointEqTest


theorem testFormula_model {M : ZFSet} (hM : M.IsTransitive) {n}
    (d : DeltaZero n) (v : Fin n → membershipSetStructure M) :
    (testFormula d).Realize v ↔ d.Satisfies (· ∈ ·) (fun i => (v i).val.value) := by
  rw [testFormula, Formula.realize_relabel, BoundedFormula.realize_toFormula]
  have he : ((v ∘ Sum.elim Empty.elim id) ∘ Sum.inl) =
      (Empty.elim : Empty → membershipSetStructure M) := funext fun i => Empty.elim i
  rw [he]
  change d.compile.Realize Empty.elim v ↔ _
  rw [DeltaZero.realize_compile_model, DeltaZero.satisfies_absolute hM, DeltaZero.satisfies_setUniverse]

theorem pointEqTest_iff {A O T σ τ : ZFSet} (hA : A.IsTransitive)
    (hσ : σ ∈ A) (hτ : τ ∈ A) (hO : ∀ p q : CodedCondition P,
      ZFSet.pair p.val q.val ∈ O ↔ p ≤ q) (p : CodedCondition P) :
    pointEqTest.Satisfies (· ∈ ·) ![A,p.val,σ,τ,P,O,T] ↔ EqClause T p σ τ := by
  change (_ ∧ _) ↔ (_ ∧ _)
  apply and_congr
  · exact eqSideTest_iff hA hσ hO p
  · have h := eqSideTest_iff (T := T) (τ := σ) hA hτ hO p
    simpa only [satisfies_eqSideTest, Matrix.cons_val] using h

theorem pointMemFormula_model {M : ZFSet} (hM : M.IsTransitive)
    (A p σ τ PP O E : membershipSetStructure M)
    [Preorder (CodedCondition PP.val.value)]
    (hA : A.val.value.IsTransitive) (hτ : τ.val.value ∈ A.val.value)
    (hp : p.val.value ∈ PP.val.value)
    (hO : ∀ p q : CodedCondition PP.val.value,
      ZFSet.pair p.val q.val ∈ O.val.value ↔ p ≤ q) :
    pointMemFormula.Realize ![A,p,σ,τ,PP,O,E] ↔
      MemClause E.val.value (⟨p.val.value,hp⟩ : CodedCondition PP.val.value)
        σ.val.value τ.val.value := by
  rw [pointMemFormula, testFormula_model hM]
  have hv : (fun i => (![A,p,σ,τ,PP,O,E] i).val.value) =
      ![A.val.value,p.val.value,σ.val.value,τ.val.value,PP.val.value,O.val.value,E.val.value] := by
    ext i; fin_cases i <;> rfl
  rw [hv]
  exact memClauseTest_iff hA hτ hO ⟨p.val.value,hp⟩

theorem pointEqFormula_model {M : ZFSet} (hM : M.IsTransitive)
    (A p σ τ PP O T : membershipSetStructure M)
    [Preorder (CodedCondition PP.val.value)]
    (hA : A.val.value.IsTransitive) (hσ : σ.val.value ∈ A.val.value)
    (hτ : τ.val.value ∈ A.val.value) (hp : p.val.value ∈ PP.val.value)
    (hO : ∀ p q : CodedCondition PP.val.value,
      ZFSet.pair p.val q.val ∈ O.val.value ↔ p ≤ q) :
    pointEqFormula.Realize ![A,p,σ,τ,PP,O,T] ↔
      EqClause T.val.value (⟨p.val.value,hp⟩ : CodedCondition PP.val.value)
        σ.val.value τ.val.value := by
  rw [pointEqFormula, testFormula_model hM]
  have hv : (fun i => (![A,p,σ,τ,PP,O,T] i).val.value) =
      ![A.val.value,p.val.value,σ.val.value,τ.val.value,PP.val.value,O.val.value,T.val.value] := by
    ext i; fin_cases i <;> rfl
  rw [hv]
  exact pointEqTest_iff hA hσ hτ hO ⟨p.val.value,hp⟩

/-- Raw subname detection includes labels outside the condition set. -/
def subnameTest {n} (ρ σ : Fin n) : DeltaZero n :=
  .existsMem σ (.existsMem (Fin.last n) (.existsMem (Fin.last (n+1))
    (.orderedPairTest (Fin.last n).castSucc.castSucc ρ.castSucc.castSucc.castSucc
      (Fin.last (n+2)))))

theorem satisfies_subnameTest {n} (ρ σ : Fin n) (v : Fin n → ZFSet) :
    (subnameTest ρ σ).Satisfies (· ∈ ·) v ↔ codeSubname (v ρ) (v σ) := by
  simp only [subnameTest, DeltaZero.satisfies_existsMem,
    DeltaZero.satisfies_orderedPairTest, Fin.snoc_last, Fin.snoc_castSucc]
  constructor
  · rintro ⟨z, hz, u, _, r, _, he⟩
    exact ⟨r, he ▸ hz⟩
  · rintro ⟨r, hr⟩
    exact ⟨ZFSet.pair (v ρ) r, hr, {v ρ,r}, by simp [ZFSet.pair], r, by simp, rfl⟩

def prodSubsetTest {n} (D A B : Fin n) : DeltaZero n :=
  .allMem D (.existsMem A.castSucc (.existsMem B.castSucc.castSucc
    (.orderedPairTest (Fin.last n).castSucc.castSucc
      (Fin.last (n+1)).castSucc (Fin.last (n+2)))))

theorem satisfies_prodSubsetTest {n} (D A B : Fin n) (v : Fin n → ZFSet) :
    (prodSubsetTest D A B).Satisfies (· ∈ ·) v ↔ v D ⊆ ZFSet.prod (v A) (v B) := by
  simp only [prodSubsetTest, DeltaZero.Satisfies, DeltaZero.satisfies_existsMem,
    DeltaZero.satisfies_orderedPairTest, Fin.snoc_last, Fin.snoc_castSucc,
    ZFSet.subset_def, ZFSet.mem_prod]

def closedTest : DeltaZero 6 :=
  .allMem 0 (.allMem 0 (DeltaZero.impTest (.pairMemTest 3 6 7)
    (.allMem 0 (.and
      (DeltaZero.impTest (subnameTest 8 6) (.and (.pairMemTest 3 8 7) (.pairMemTest 3 7 8)))
      (DeltaZero.impTest (subnameTest 8 7) (.and (.pairMemTest 3 6 8) (.pairMemTest 3 8 6)))))))

/-- Predecessor closure written with bounded name quantifiers. -/
def ClosedOn (A D : ZFSet) : Prop :=
  ∀ σ ∈ A, ∀ τ ∈ A, ZFSet.pair σ τ ∈ D → ∀ ρ ∈ A,
    (codeSubname ρ σ → ZFSet.pair ρ τ ∈ D ∧ ZFSet.pair τ ρ ∈ D) ∧
    (codeSubname ρ τ → ZFSet.pair σ ρ ∈ D ∧ ZFSet.pair ρ σ ∈ D)

theorem satisfies_closedTest (v : Fin 6 → ZFSet) :
    closedTest.Satisfies (· ∈ ·) v ↔ ClosedOn (v 0) (v 3) := by
  simp [closedTest, ClosedOn, DeltaZero.Satisfies, DeltaZero.satisfies_impTest,
    DeltaZero.satisfies_pairMemTest, satisfies_subnameTest,
    Fin.snoc]
  rfl

theorem closedOn_iff {A D : ZFSet} (hA : A.IsTransitive)
    (hd : D ⊆ ZFSet.prod A A) : ClosedOn A D ↔
      ∀ σ τ, ZFSet.pair σ τ ∈ D → ∀ x,
        NamePairLt x (σ,τ) → ZFSet.pair x.1 x.2 ∈ D := by
  constructor
  · intro h σ τ hst x hx
    have hab := ZFSet.pair_mem_prod.mp (hd hst)
    cases hx with
    | left hr => exact (h σ hab.1 τ hab.2 hst _
        (codeSubname_mem_of_transitive hA hab.1 hr)).1 hr |>.1
    | swapLeft hr => exact (h σ hab.1 τ hab.2 hst _
        (codeSubname_mem_of_transitive hA hab.1 hr)).1 hr |>.2
    | right hr => exact (h σ hab.1 τ hab.2 hst _
        (codeSubname_mem_of_transitive hA hab.2 hr)).2 hr |>.1
    | swapRight hr => exact (h σ hab.1 τ hab.2 hst _
        (codeSubname_mem_of_transitive hA hab.2 hr)).2 hr |>.2
  · intro h σ _ τ _ hd ρ _
    exact ⟨fun hr => ⟨h σ τ hd _ (.left hr), h σ τ hd _ (.swapLeft hr)⟩,
      fun hr => ⟨h σ τ hd _ (.right hr), h σ τ hd _ (.swapRight hr)⟩⟩

def clausesTest : DeltaZero 6 :=
  .allMem 0 (.allMem 0 (DeltaZero.impTest (.pairMemTest 3 6 7)
    (.allMem 1 (.and
      (DeltaZero.equivalenceTest (holdsTest 4 8 6 7) (eqClauseTest 0 1 2 5 8 6 7))
      (DeltaZero.equivalenceTest (holdsTest 5 8 6 7) (memClauseTest 0 1 2 4 8 6 7))))))

/-- Six free parameters A,P,O,D,E,T; every quantifier is membership-bounded. -/
def goodTableTest : DeltaZero 6 :=
  .and (prodSubsetTest 3 0 0) (.and (prodSubsetTest 4 1 3)
    (.and (prodSubsetTest 5 1 3) (.and closedTest clausesTest)))

def goodTableFormula : membershipLanguage.Formula (Fin 6) := testFormula goodTableTest


theorem satisfies_clausesTest (v : Fin 6 → ZFSet) :
    clausesTest.Satisfies (· ∈ ·) v ↔
      ∀ σ ∈ v 0, ∀ τ ∈ v 0, ZFSet.pair σ τ ∈ v 3 → ∀ p ∈ v 1,
        (Holds (v 4) p σ τ ↔
          pointEqTest.Satisfies (· ∈ ·) ![v 0,p,σ,τ,v 1,v 2,v 5]) ∧
        (Holds (v 5) p σ τ ↔
          pointMemTest.Satisfies (· ∈ ·) ![v 0,p,σ,τ,v 1,v 2,v 4]) := by
  simp [clausesTest, pointEqTest, pointMemTest, eqClauseTest,
    DeltaZero.Satisfies, DeltaZero.satisfies_impTest, DeltaZero.satisfies_equivalenceTest,
    satisfies_holdsTest, satisfies_memClauseTest, satisfies_eqSideTest,
    DeltaZero.satisfies_pairMemTest, Fin.snoc]
  rfl

theorem clausesTest_iff {A O D E T : ZFSet} (hA : A.IsTransitive)
    (hd : D ⊆ ZFSet.prod A A)
    (hO : ∀ p q : CodedCondition P, ZFSet.pair p.val q.val ∈ O ↔ p ≤ q) :
    clausesTest.Satisfies (· ∈ ·) ![A,P,O,D,E,T] ↔
      (∀ σ τ, ZFSet.pair σ τ ∈ D → ∀ p : CodedCondition P,
        Holds E p.val σ τ ↔ EqClause T p σ τ) ∧
      (∀ σ τ, ZFSet.pair σ τ ∈ D → ∀ p : CodedCondition P,
        Holds T p.val σ τ ↔ MemClause E p σ τ) := by
  rw [satisfies_clausesTest]
  simp only [Matrix.cons_val]
  constructor
  · intro h
    constructor
    · intro σ τ hx p
      have hab := ZFSet.pair_mem_prod.mp (hd hx)
      exact ((h σ hab.1 τ hab.2 hx p.val p.mem).1).trans
        (pointEqTest_iff hA hab.1 hab.2 hO p)
    · intro σ τ hx p
      have hab := ZFSet.pair_mem_prod.mp (hd hx)
      exact ((h σ hab.1 τ hab.2 hx p.val p.mem).2).trans
        (memClauseTest_iff hA hab.2 hO p)
  · intro h σ hσ τ hτ hx p hp
    exact ⟨(h.1 σ τ hx ⟨p,hp⟩).trans (pointEqTest_iff hA hσ hτ hO ⟨p,hp⟩).symm,
      (h.2 σ τ hx ⟨p,hp⟩).trans (memClauseTest_iff hA hτ hO ⟨p,hp⟩).symm⟩

/-- Exact recognition of data-only Good; A is an actual transitive name bound. -/
theorem goodTableTest_iff {A O D E T : ZFSet} (hA : A.IsTransitive)
    (hO : ∀ p q : CodedCondition P, ZFSet.pair p.val q.val ∈ O ↔ p ≤ q) :
    goodTableTest.Satisfies (· ∈ ·) ![A,P,O,D,E,T] ↔ Good (P := P) A D E T := by
  simp only [goodTableTest, DeltaZero.Satisfies, satisfies_prodSubsetTest,
    satisfies_closedTest, Matrix.cons_val]
  constructor
  · rintro ⟨hd, he, ht, hc, hcl⟩
    have hh := (clausesTest_iff hA hd hO).mp hcl
    exact ⟨hd, (closedOn_iff hA hd).mp hc, he, ht, hh.1, hh.2⟩
  · intro h
    exact ⟨h.domain, h.eq_bound, h.mem_bound, (closedOn_iff hA h.domain).mpr h.closed,
      (clausesTest_iff hA h.domain hO).mpr ⟨h.eq_clause,h.mem_clause⟩⟩

/-- Pure membership model semantics. Transitivity alone supplies every witness;
no extra predicates or desired forcing graph are parameters. -/
theorem goodTableFormula_model {M : ZFSet} (hM : M.IsTransitive)
    (A PP O D E T : membershipSetStructure M)
    [Preorder (CodedCondition PP.val.value)] (hA : A.val.value.IsTransitive)
    (hO : ∀ p q : CodedCondition PP.val.value,
      ZFSet.pair p.val q.val ∈ O.val.value ↔ p ≤ q) :
    goodTableFormula.Realize ![A,PP,O,D,E,T] ↔
      Good (P := PP.val.value) A.val.value D.val.value E.val.value T.val.value := by
  rw [goodTableFormula, testFormula_model hM]
  have hv : (fun i => (![A,PP,O,D,E,T] i).val.value) =
      ![A.val.value,PP.val.value,O.val.value,D.val.value,E.val.value,T.val.value] := by
    ext i; fin_cases i <;> rfl
  rw [hv]
  exact goodTableTest_iff hA hO

end TuringJump.Models.SetForcing.AtomicTables
