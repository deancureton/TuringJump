module

public import TuringJump.Models.SetForcing.ClauseFormula
public import TuringJump.Models.ZF.SetClosure

/-! Actual generic-filter transport through a common dense suborder. The lower
construction explicitly requires cofinality inside the source filter.
`sourceCofinal_of_model_generic_zf` derives it from ordinary genericity over the
original transitive ground. `transportFilter_model_generic_zf` proves ordinary
target genericity in that same ground by literal bounded Separation.

The embeddings, dense images, and retained graph/order tables are genuine input
data. Realizing them for any particular finite codec is a separate obligation.
No name translation or equality of generated extensions is asserted here. -/

@[expose] public section
namespace TuringJump.Models.SetForcing.DenseSuborder

variable {D P Q : ZFSet.{0}} [Preorder (CodedCondition D)]
  [Preorder (CodedCondition P)] [Preorder (CodedCondition Q)]

/-- The common suborder is cofinal inside this particular filter. -/
def SourceCofinal (i : CodedCondition D ↪o CodedCondition P)
    (F : Order.PFilter (CodedCondition P)) : Prop :=
  ∀ p ∈ F, ∃ d, i d ∈ F ∧ i d ≤ p

/-- Actual upward closure of the common-suborder portion of the source filter. -/
noncomputable def transportFilter (i : CodedCondition D ↪o CodedCondition P)
    (j : CodedCondition D ↪o CodedCondition Q)
    (F : Order.PFilter (CodedCondition P)) (hcof : SourceCofinal i F) :
    Order.PFilter (CodedCondition Q) :=
  Order.IsPFilter.toPFilter (Order.IsPFilter.of_def
    (F := {q | ∃ d, i d ∈ F ∧ j d ≤ q})
    (by obtain ⟨p,hp⟩ := F.nonempty
        obtain ⟨d,hd,_⟩ := hcof p hp
        exact ⟨j d,d,hd,le_rfl⟩)
    (by rintro q ⟨d,hd,hdq⟩ r ⟨e,he,her⟩
        obtain ⟨p,hp,hpd,hpe⟩ := F.directed _ hd _ he
        obtain ⟨c,hc,hcp⟩ := hcof p hp
        exact ⟨j c,⟨c,hc,le_rfl⟩,
          le_trans (j.monotone (i.le_iff_le.mp (le_trans hcp hpd))) hdq,
          le_trans (j.monotone (i.le_iff_le.mp (le_trans hcp hpe))) her⟩)
    (by rintro q r hqr ⟨d,hd,hdq⟩
        exact ⟨d,hd,le_trans hdq hqr⟩))


@[simp] theorem mem_transportFilter_iff (i : CodedCondition D ↪o CodedCondition P)
    (j : CodedCondition D ↪o CodedCondition Q)
    (F : Order.PFilter (CodedCondition P)) (hcof : SourceCofinal i F)
    (d : CodedCondition D) :
    j d ∈ transportFilter i j F hcof ↔ i d ∈ F := by
  constructor
  · rintro ⟨e,he,hed⟩
    exact Order.PFilter.mem_of_le (i.monotone (j.le_iff_le.mp hed)) he
  · intro hd
    exact ⟨d,hd,le_rfl⟩

theorem transportFilter_cofinal (i : CodedCondition D ↪o CodedCondition P)
    (j : CodedCondition D ↪o CodedCondition Q)
    (F : Order.PFilter (CodedCondition P)) (hcof : SourceCofinal i F) :
    SourceCofinal j (transportFilter i j F hcof) := by
  rintro q ⟨d,hd,hdq⟩
  exact ⟨d,⟨d,hd,le_rfl⟩,hdq⟩


/-- The actual graph of the embedding, retained as a set parameter.
Separation on the product avoids a smallness instance for the condition wrapper. -/
noncomputable def projectionTable (i : CodedCondition D ↪o CodedCondition P) : ZFSet :=
  ZFSet.sep (fun z => ∃ d, z = ZFSet.pair d.val (i d).val) (ZFSet.prod D P)

theorem pair_mem_projectionTable (i : CodedCondition D ↪o CodedCondition P)
    (d : CodedCondition D) (p : CodedCondition P) :
    ZFSet.pair d.val p.val ∈ projectionTable i ↔ i d = p := by
  rw [projectionTable, ZFSet.mem_sep]
  constructor
  · rintro ⟨_,e,he⟩
    obtain ⟨hed,hep⟩ := ZFSet.pair_inj.mp he
    have h : d = e := CodedCondition.ext hed
    exact h ▸ CodedCondition.ext hep.symm
  · intro h
    exact ⟨ZFSet.mem_prod.mpr ⟨d.val,d.mem,p.val,p.mem,rfl⟩,
      d,congrArg (ZFSet.pair d.val) (congrArg CodedCondition.val h.symm)⟩


/-- Parameters P,D,order(P),graph(i),p; candidate q is last.
The first disjunct puts q in the common suborder below p; the second
states their incompatibility. Every quantifier has a literal set bound. -/
def cofinalTest : DeltaZero 6 :=
  .not (.and
    (.not (DeltaZero.existsMem 1 (DeltaZero.existsMem 0
      (.and (DeltaZero.pairMemTest 3 6 7)
        (.and (.eq 7 5) (DeltaZero.pairMemTest 2 7 4))))))
    (.not (.not (DeltaZero.existsMem 0
      (.and (DeltaZero.pairMemTest 2 6 5) (DeltaZero.pairMemTest 2 6 4))))))

private theorem satisfies_cofinalTest (v : Fin 6 → ZFSet) :
    DeltaZero.Satisfies (· ∈ ·) cofinalTest v ↔
      (∃ d ∈ v 1, ∃ r ∈ v 0, ZFSet.pair d r ∈ v 3 ∧
        r = v 5 ∧ ZFSet.pair r (v 4) ∈ v 2) ∨
      ¬ ∃ s ∈ v 0, ZFSet.pair s (v 5) ∈ v 2 ∧ ZFSet.pair s (v 4) ∈ v 2 := by
  classical
  simp only [cofinalTest, DeltaZero.Satisfies, DeltaZero.satisfies_existsMem,
    DeltaZero.satisfies_pairMemTest]
  simp only [not_and_or, not_not]
  rfl

noncomputable def cofinalCode (i : CodedCondition D ↪o CodedCondition P)
    (p : CodedCondition P) : ZFSet :=
  ZFSet.sep (fun q => DeltaZero.Satisfies (· ∈ ·) cofinalTest
    ![P,D,forcingOrderTable (P := P),projectionTable i,p.val,q]) P

theorem mem_cofinalCode (i : CodedCondition D ↪o CodedCondition P)
    (p q : CodedCondition P) :
    q.val ∈ cofinalCode i p ↔
      (∃ d, i d = q ∧ i d ≤ p) ∨ ¬ ∃ s : CodedCondition P, s ≤ q ∧ s ≤ p := by
  rw [cofinalCode, ZFSet.mem_sep, and_iff_right q.mem, satisfies_cofinalTest]
  change ((∃ d ∈ D, ∃ r ∈ P, ZFSet.pair d r ∈ projectionTable i ∧
    r = q.val ∧ ZFSet.pair r p.val ∈ (forcingOrderTable (P := P))) ∨
    ¬ ∃ s ∈ P, ZFSet.pair s q.val ∈ (forcingOrderTable (P := P)) ∧
      ZFSet.pair s p.val ∈ (forcingOrderTable (P := P))) ↔ _
  have hleft : (∃ d ∈ D, ∃ r ∈ P, ZFSet.pair d r ∈ projectionTable i ∧
      r = q.val ∧ ZFSet.pair r p.val ∈ (forcingOrderTable (P := P))) ↔
      ∃ d, i d = q ∧ i d ≤ p := by
    constructor
    · rintro ⟨d,hd,r,hr,hdr,hrq,hrp⟩
      have he := (pair_mem_projectionTable i ⟨d,hd⟩ ⟨r,hr⟩).mp hdr
      exact ⟨⟨d,hd⟩,he.trans (CodedCondition.ext hrq),
        he ▸ (pair_mem_forcingOrderTable ⟨r,hr⟩ p).mp hrp⟩
    · rintro ⟨d,hdq,hdp⟩
      exact ⟨d.val,d.mem,(i d).val,(i d).mem,
        (pair_mem_projectionTable i d (i d)).mpr rfl,
        congrArg CodedCondition.val hdq,
        (pair_mem_forcingOrderTable _ _).mpr hdp⟩
  apply or_congr hleft
  apply not_congr
  constructor
  · rintro ⟨s,hs,hsq,hsp⟩
    exact ⟨⟨s,hs⟩,(pair_mem_forcingOrderTable _ _).mp hsq,
      (pair_mem_forcingOrderTable _ _).mp hsp⟩
  · rintro ⟨s,hsq,hsp⟩
    exact ⟨s.val,s.mem,(pair_mem_forcingOrderTable _ _).mpr hsq,
      (pair_mem_forcingOrderTable _ _).mpr hsp⟩

theorem cofinalCode_dense (i : CodedCondition D ↪o CodedCondition P)
    (hi : ∀ p, ∃ d, i d ≤ p) (p : CodedCondition P) : CodedDense P (cofinalCode i p) := by
  classical
  intro q
  by_cases h : ∃ s : CodedCondition P, s ≤ q ∧ s ≤ p
  · obtain ⟨s,hsq,hsp⟩ := h
    obtain ⟨d,hd⟩ := hi s
    exact ⟨i d,le_trans hd hsq,(mem_cofinalCode i p (i d)).mpr
      (Or.inl ⟨d,rfl,le_trans hd hsp⟩)⟩
  · exact ⟨q,le_rfl,(mem_cofinalCode i p q).mpr (Or.inr h)⟩

theorem cofinalCode_mem_zf {M : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipZFTheory)
    (i : CodedCondition D ↪o CodedCondition P)
    (hP : P ∈ M) (hD : D ∈ M) (hO : forcingOrderTable (P := P) ∈ M)
    (hI : projectionTable i ∈ M) (p : CodedCondition P) : cofinalCode i p ∈ M := by
  let v : Fin 5 → ZFSet := ![P,D,forcingOrderTable (P := P),projectionTable i,p.val]
  have hp : p.val ∈ M := hM _ hP p.mem
  have hv : ∀ k, v k ∈ M := by
    intro k
    fin_cases k <;> simp [v, hP, hD, hO, hI, hp]
  have hs := ZFSetClosure.deltaZero_sep_mem_of_mem hM ht cofinalTest v hv
  have he : cofinalCode i p =
      ZFSet.sep (fun z => DeltaZero.Satisfies (· ∈ ·) cofinalTest (Fin.snoc v z)) P := by
    unfold cofinalCode
    apply congrArg (fun f => ZFSet.sep f P)
    funext z
    apply congrArg (DeltaZero.Satisfies (· ∈ ·) cofinalTest)
    funext k
    fin_cases k <;> rfl
  rw [he]
  exact hs

/-- Ordinary genericity in the original ground supplies actual filter cofinality. -/
theorem sourceCofinal_of_model_generic_zf {M : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipZFTheory)
    (i : CodedCondition D ↪o CodedCondition P) (hi : ∀ p, ∃ d, i d ≤ p)
    (hP : P ∈ M) (hD : D ∈ M) (hO : forcingOrderTable (P := P) ∈ M)
    (hI : projectionTable i ∈ M) (F : Order.PFilter (CodedCondition P))
    (hg : ∀ E ∈ M, CodedDense P E → ∃ q : CodedCondition P, q ∈ F ∧ q.val ∈ E) :
    SourceCofinal i F := by
  intro p hp
  obtain ⟨q,hq,hqc⟩ := hg (cofinalCode i p)
    (cofinalCode_mem_zf hM ht i hP hD hO hI p) (cofinalCode_dense i hi p)
  rcases (mem_cofinalCode i p q).mp hqc with ⟨d,hdq,hdp⟩ | hinc
  · exact ⟨d,hdq.symm ▸ hq,hdp⟩
  · obtain ⟨s,hs,hsq,hsp⟩ := F.directed _ hq _ hp
    exact False.elim (hinc ⟨s,hsq,hsp⟩)


/-- Parameters P,D,Q,order(P),graph(i),graph(j),E; candidate p is last. -/
def pullbackTest : DeltaZero 8 :=
  DeltaZero.existsMem 1 (DeltaZero.existsMem 0 (DeltaZero.existsMem 2
    (.and (DeltaZero.pairMemTest 4 8 9)
      (.and (DeltaZero.pairMemTest 5 8 10)
        (.and (.eq 9 7) (.mem 10 6))))))

private theorem satisfies_pullbackTest (v : Fin 8 → ZFSet) :
    pullbackTest.Satisfies (· ∈ ·) v ↔
      ∃ d ∈ v 1, ∃ r ∈ v 0, ∃ s ∈ v 2,
        ZFSet.pair d r ∈ v 4 ∧ ZFSet.pair d s ∈ v 5 ∧
        r = v 7 ∧ s ∈ v 6 := by
  simp only [pullbackTest, DeltaZero.satisfies_existsMem, DeltaZero.Satisfies,
    DeltaZero.satisfies_pairMemTest]
  rfl

/-- The actual dense pullback of an arbitrary target code, as an ambient ZF set. -/
noncomputable def pullbackCode (i : CodedCondition D ↪o CodedCondition P)
    (j : CodedCondition D ↪o CodedCondition Q) (E : ZFSet) : ZFSet :=
  ZFSet.sep (fun p => pullbackTest.Satisfies (· ∈ ·)
    ![P,D,Q,forcingOrderTable (P := P),projectionTable i,projectionTable j,E,p]) P

theorem mem_pullbackCode (i : CodedCondition D ↪o CodedCondition P)
    (j : CodedCondition D ↪o CodedCondition Q) (E : ZFSet) (p : CodedCondition P) :
    p.val ∈ pullbackCode i j E ↔ ∃ d, i d = p ∧ (j d).val ∈ E := by
  rw [pullbackCode, ZFSet.mem_sep, and_iff_right p.mem, satisfies_pullbackTest]
  change (∃ d ∈ D, ∃ r ∈ P, ∃ s ∈ Q,
    ZFSet.pair d r ∈ projectionTable i ∧ ZFSet.pair d s ∈ projectionTable j ∧
    r = p.val ∧ s ∈ E) ↔ _
  constructor
  · rintro ⟨d,hd,r,hr,s,hs,hdr,hds,hrp,hsE⟩
    have hi := (pair_mem_projectionTable i ⟨d,hd⟩ ⟨r,hr⟩).mp hdr
    have hj := (pair_mem_projectionTable j ⟨d,hd⟩ ⟨s,hs⟩).mp hds
    exact ⟨⟨d,hd⟩,hi.trans (CodedCondition.ext hrp),
      (congrArg CodedCondition.val hj).symm ▸ hsE⟩
  · rintro ⟨d,hdp,hdE⟩
    exact ⟨d.val,d.mem,(i d).val,(i d).mem,(j d).val,(j d).mem,
      (pair_mem_projectionTable i d (i d)).mpr rfl,
      (pair_mem_projectionTable j d (j d)).mpr rfl,
      congrArg CodedCondition.val hdp,hdE⟩

/-- Open dense target sets suffice for pullback density. Arbitrary dense sets
will first be replaced by their downward closure. -/
theorem pullbackCode_dense (i : CodedCondition D ↪o CodedCondition P)
    (j : CodedCondition D ↪o CodedCondition Q)
    (hi : ∀ p, ∃ d, i d ≤ p) (hj : ∀ q, ∃ d, j d ≤ q)
    {E : ZFSet} (hE : CodedDense Q E)
    (hopen : ∀ (q r : CodedCondition Q), r ≤ q → q.val ∈ E → r.val ∈ E) :
    CodedDense P (pullbackCode i j E) := by
  intro p
  obtain ⟨d,hd⟩ := hi p
  obtain ⟨q,hqd,hqE⟩ := hE (j d)
  obtain ⟨e,he⟩ := hj q
  have hed : e ≤ d := j.le_iff_le.mp (le_trans he hqd)
  exact ⟨i e,le_trans (i.monotone hed) hd,
    (mem_pullbackCode i j E (i e)).mpr ⟨e,rfl,hopen q (j e) he hqE⟩⟩

theorem pullbackCode_mem_zf {M : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipZFTheory)
    (i : CodedCondition D ↪o CodedCondition P)
    (j : CodedCondition D ↪o CodedCondition Q)
    (hP : P ∈ M) (hD : D ∈ M) (hQ : Q ∈ M)
    (hO : forcingOrderTable (P := P) ∈ M)
    (hI : projectionTable i ∈ M) (hJ : projectionTable j ∈ M)
    {E : ZFSet} (hE : E ∈ M) : pullbackCode i j E ∈ M := by
  let v : Fin 7 → ZFSet :=
    ![P,D,Q,forcingOrderTable (P := P),projectionTable i,projectionTable j,E]
  have hv : ∀ k, v k ∈ M := by
    intro k
    fin_cases k <;> simp [v,hP,hD,hQ,hO,hI,hJ,hE]
  have hs := ZFSetClosure.deltaZero_sep_mem_of_mem hM ht pullbackTest v hv
  have he : pullbackCode i j E =
      ZFSet.sep (fun z => pullbackTest.Satisfies (· ∈ ·) (Fin.snoc v z)) P := by
    unfold pullbackCode
    apply congrArg (fun f => ZFSet.sep f P)
    funext z
    apply congrArg (DeltaZero.Satisfies (· ∈ ·) pullbackTest)
    funext k
    fin_cases k <;> rfl
  rw [he]
  exact hs


/-- Parameters Q,order(Q),E; the candidate is last. -/
def downwardTest : DeltaZero 4 :=
  DeltaZero.existsMem 0 (.and (.mem 4 2) (DeltaZero.pairMemTest 1 3 4))

noncomputable def downwardCode (E : ZFSet) : ZFSet :=
  ZFSet.sep (fun q => downwardTest.Satisfies (· ∈ ·)
    ![Q,forcingOrderTable (P := Q),E,q]) Q

theorem mem_downwardCode (E : ZFSet) (q : CodedCondition Q) :
    q.val ∈ downwardCode (Q := Q) E ↔
      ∃ r : CodedCondition Q, r.val ∈ E ∧ q ≤ r := by
  rw [downwardCode, ZFSet.mem_sep, and_iff_right q.mem]
  simp only [downwardTest, DeltaZero.satisfies_existsMem, DeltaZero.Satisfies,
    DeltaZero.satisfies_pairMemTest]
  change (∃ r ∈ Q, r ∈ E ∧ ZFSet.pair q.val r ∈ forcingOrderTable (P := Q)) ↔ _
  constructor
  · rintro ⟨r,hr,hrE,hqr⟩
    exact ⟨⟨r,hr⟩,hrE,(pair_mem_forcingOrderTable q ⟨r,hr⟩).mp hqr⟩
  · rintro ⟨r,hrE,hqr⟩
    exact ⟨r.val,r.mem,hrE,(pair_mem_forcingOrderTable _ _).mpr hqr⟩

theorem downwardCode_dense {E : ZFSet} (hE : CodedDense Q E) :
    CodedDense Q (downwardCode (Q := Q) E) := by
  intro q
  obtain ⟨r,hr,hrE⟩ := hE q
  exact ⟨r,hr,(mem_downwardCode E r).mpr ⟨r,hrE,le_rfl⟩⟩

theorem downwardCode_open (E : ZFSet) (q r : CodedCondition Q)
    (hrq : r ≤ q) (hq : q.val ∈ downwardCode (Q := Q) E) :
    r.val ∈ downwardCode (Q := Q) E := by
  obtain ⟨s,hs,hqs⟩ := (mem_downwardCode E q).mp hq
  exact (mem_downwardCode E r).mpr ⟨s,hs,le_trans hrq hqs⟩

theorem downwardCode_mem_zf {M : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipZFTheory)
    (hQ : Q ∈ M) (hO : forcingOrderTable (P := Q) ∈ M)
    {E : ZFSet} (hE : E ∈ M) : downwardCode (Q := Q) E ∈ M := by
  let v : Fin 3 → ZFSet := ![Q,forcingOrderTable (P := Q),E]
  have hv : ∀ k, v k ∈ M := by
    intro k
    fin_cases k <;> simp [v,hQ,hO,hE]
  have hs := ZFSetClosure.deltaZero_sep_mem_of_mem hM ht downwardTest v hv
  have he : downwardCode (Q := Q) E =
      ZFSet.sep (fun z => downwardTest.Satisfies (· ∈ ·) (Fin.snoc v z)) Q := by
    unfold downwardCode
    apply congrArg (fun f => ZFSet.sep f Q)
    funext z
    apply congrArg (DeltaZero.Satisfies (· ∈ ·) downwardTest)
    funext k
    fin_cases k <;> rfl
  rw [he]
  exact hs

/-- Transport meets every ordinary dense code in the same original ground.
No countability or closure family is assumed. -/
theorem transportFilter_model_generic_zf {M : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipZFTheory)
    (i : CodedCondition D ↪o CodedCondition P)
    (j : CodedCondition D ↪o CodedCondition Q)
    (hi : ∀ p, ∃ d, i d ≤ p) (hj : ∀ q, ∃ d, j d ≤ q)
    (hP : P ∈ M) (hD : D ∈ M) (hQ : Q ∈ M)
    (hOP : forcingOrderTable (P := P) ∈ M)
    (hOQ : forcingOrderTable (P := Q) ∈ M)
    (hI : projectionTable i ∈ M) (hJ : projectionTable j ∈ M)
    (F : Order.PFilter (CodedCondition P))
    (hg : ∀ E ∈ M, CodedDense P E → ∃ p : CodedCondition P, p ∈ F ∧ p.val ∈ E) :
    let hc := sourceCofinal_of_model_generic_zf hM ht i hi hP hD hOP hI F hg
    ∀ E ∈ M, CodedDense Q E →
      ∃ q : CodedCondition Q, q ∈ transportFilter i j F hc ∧ q.val ∈ E := by
  dsimp only
  intro E hEM hE
  let U := downwardCode (Q := Q) E
  have hUM : U ∈ M := downwardCode_mem_zf hM ht hQ hOQ hEM
  have hUd : CodedDense Q U := downwardCode_dense hE
  obtain ⟨p,hp,hpc⟩ := hg (pullbackCode i j U)
    (pullbackCode_mem_zf hM ht i j hP hD hQ hOP hI hJ hUM)
    (pullbackCode_dense i j hi hj hUd (downwardCode_open E))
  obtain ⟨d,hdp,hdU⟩ := (mem_pullbackCode i j U p).mp hpc
  have hdF : i d ∈ F := hdp.symm ▸ hp
  obtain ⟨q,hqE,hdq⟩ := (mem_downwardCode E (j d)).mp hdU
  exact ⟨q,⟨d,hdF,hdq⟩,hqE⟩


/-- Transport a generic filter through a common dense suborder, preserving the
common trace and the ground model. Both filters are cofinal over the suborder. -/
theorem exists_model_generic_transport_zf {M : ZFSet} (hM : M.IsTransitive)
    (ht : membershipSetStructure M ⊨ membershipZFTheory)
    (i : CodedCondition D ↪o CodedCondition P)
    (j : CodedCondition D ↪o CodedCondition Q)
    (hi : ∀ p, ∃ d, i d ≤ p) (hj : ∀ q, ∃ d, j d ≤ q)
    (hP : P ∈ M) (hD : D ∈ M) (hQ : Q ∈ M)
    (hOP : forcingOrderTable (P := P) ∈ M)
    (hOQ : forcingOrderTable (P := Q) ∈ M)
    (hI : projectionTable i ∈ M) (hJ : projectionTable j ∈ M)
    (F : Order.PFilter (CodedCondition P))
    (hg : ∀ E ∈ M, CodedDense P E → ∃ p : CodedCondition P, p ∈ F ∧ p.val ∈ E) :
    ∃ G : Order.PFilter (CodedCondition Q),
      SourceCofinal i F ∧ SourceCofinal j G ∧
      (∀ d, j d ∈ G ↔ i d ∈ F) ∧
      (∀ E ∈ M, CodedDense Q E → ∃ q : CodedCondition Q, q ∈ G ∧ q.val ∈ E) := by
  let hc := sourceCofinal_of_model_generic_zf hM ht i hi hP hD hOP hI F hg
  exact ⟨transportFilter i j F hc,hc,transportFilter_cofinal i j F hc,
    mem_transportFilter_iff i j F hc,
    transportFilter_model_generic_zf hM ht i j hi hj hP hD hQ hOP hOQ hI hJ F hg⟩


end TuringJump.Models.SetForcing.DenseSuborder
