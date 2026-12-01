module

public import TuringJump.Coding.Index.OrderEnumeration
public import TuringJump.Coding.Index.Join
public import TuringJump.Computability.ComputableSuccessorNames
public import TuringJump.Coding.Index.PathDecision

/-! Uniform numeric names for an explicitly realized positive path chain.
The search retains stage and validity metadata; reduction witnesses are searched
along with candidates, rather than decided by a higher jump. -/

@[expose] public section
set_option backward.isDefEq.respectTransparency false
namespace TuringJump.Coding
open PerfectTree
noncomputable section
attribute [local instance] Classical.propDecidable

private def chainIndex (e : ℕ) : ℕ := e.unpair.2.unpair.1
private def chainWitness (e : ℕ) : ℕ := e.unpair.2.unpair.2.unpair.1
private def chainBoundWitness (e : ℕ) : ℕ := e.unpair.2.unpair.2.unpair.2
private def chainStage (e : ℕ) : ℕ := e.unpair.1

private theorem primrec_chainIndex : Primrec chainIndex :=
  (Primrec.fst.comp Primrec.unpair).comp (Primrec.snd.comp Primrec.unpair)
private theorem primrec_chainWitness : Primrec chainWitness :=
  (Primrec.fst.comp Primrec.unpair).comp
    ((Primrec.snd.comp Primrec.unpair).comp (Primrec.snd.comp Primrec.unpair))
private theorem primrec_chainBoundWitness : Primrec chainBoundWitness :=
  (Primrec.snd.comp Primrec.unpair).comp
    ((Primrec.snd.comp Primrec.unpair).comp (Primrec.snd.comp Primrec.unpair))
private theorem primrec_chainStage : Primrec chainStage := Primrec.fst.comp Primrec.unpair

private def chainSearchTest (p₀ p₁ v : ℕ) (path : ℕ → Bool)
    (diff kernel : ℕ × ℕ → Bool) (q : ℕ × ℕ) : Bool :=
  decide (chainStage q.2 = chainStage q.1 + 1) &&
    (path (chainIndex q.2) &&
      (diff (chainIndex q.2,chainIndex q.1) &&
        (kernel (Nat.pair (chainIndex q.2)
          (joinIndex ((bif (chainStage q.1).bodd then p₁ else p₀),chainIndex q.1)),
          chainWitness q.2) &&
        kernel (Nat.pair (chainIndex q.2) v,chainBoundWitness q.2))))

private theorem computableIn_chainSearchTest {B : Set ℕ} (p₀ p₁ v : ℕ)
    {path : ℕ → Bool} {diff kernel : ℕ × ℕ → Bool}
    (hp : ComputableIn {oracle B} path) (hd : ComputableIn {oracle B} diff)
    (hk : ComputableIn {oracle B} kernel) :
    ComputableIn {oracle B} (chainSearchTest p₀ p₁ v path diff kernel) := by
  have he : Primrec (fun q : ℕ × ℕ => chainIndex q.1) := primrec_chainIndex.comp Primrec.fst
  have hf : Primrec (fun q : ℕ × ℕ => chainIndex q.2) := primrec_chainIndex.comp Primrec.snd
  have hn : Primrec (fun q : ℕ × ℕ => chainStage q.1) := primrec_chainStage.comp Primrec.fst
  have hm : Primrec (fun q : ℕ × ℕ => chainStage q.2) := primrec_chainStage.comp Primrec.snd
  have hw : Primrec (fun q : ℕ × ℕ => chainWitness q.2) := primrec_chainWitness.comp Primrec.snd
  have hsel := Primrec.cond (Primrec.nat_bodd.comp hn) (.const p₁) (.const p₀)
  have hj := primrec_joinIndex.comp (hsel.pair he)
  have hargs := (Primrec₂.natPair.comp hf hj).pair hw
  have hstage := (Primrec.eq.comp hm (Primrec.succ.comp hn)).decide
  have hpath := computableIn_comp_general hp hf.computableIn
  have hdiff := computableIn_comp_general hd (hf.pair he).computableIn
  have hkernel := computableIn_comp_general hk hargs.computableIn
  have hbound := computableIn_comp_general hk
    (((Primrec₂.natPair.comp hf (.const v)).pair
      (primrec_chainBoundWitness.comp Primrec.snd)).computableIn)
  have hboth := computableIn_comp_general Primrec.and.computableIn
    (computableIn_pair_general hkernel hbound)
  have htail := computableIn_comp_general Primrec.and.computableIn
    (computableIn_pair_general hdiff hboth)
  have hbody := computableIn_comp_general Primrec.and.computableIn
    (computableIn_pair_general hpath htail)
  unfold chainSearchTest
  have h := computableIn_comp_general Primrec.and.computableIn
    (computableIn_pair_general hstage.computableIn hbody)
  exact h.of_eq (fun q ↦ rfl)

/-- The alternating paired descriptions give the next link at every stage. -/
private theorem positiveChain_link (V P₀ P₁ : Set ℕ) (T : Set (List Bool))
    (H : ℕ → Set ℕ)
    (h₀ : ∀ j U, SetReducible U V → PathThrough T U →
      (SetReducible U (setJoin P₀ (H (2*j))) ↔ U = H (2*j) ∨ U = H (2*j+1)))
    (h₁ : ∀ j U, SetReducible U V → PathThrough T U →
      (SetReducible U (setJoin P₁ (H (2*j+1))) ↔ U = H (2*j+1) ∨ U = H (2*j+2))) :
    ∀ n U, SetReducible U V → PathThrough T U →
      (SetReducible U (setJoin (bif n.bodd then P₁ else P₀) (H n)) ↔
        U = H n ∨ U = H (n+1)) := by
  intro n U hU hpath
  have hn := Nat.bodd_add_div2 n
  cases hb : n.bodd
  · have he : n = 2 * n.div2 := by simpa [hb] using hn.symm
    simpa only [Bool.cond_false, ←he] using h₀ n.div2 U hU hpath
  · have he : n = 2 * n.div2 + 1 := by simpa [hb,Nat.add_comm] using hn.symm
    have hs : 2 * n.div2 + 2 = n + 1 := by omega
    simpa only [Bool.cond_true, ←he, hs] using h₁ n.div2 U hU hpath

private theorem exists_positiveChain_names_of_tests
    (Y V P₀ P₁ : Set ℕ) (T : Set (List Bool)) (H : ℕ → Set ℕ)
    (hinj : Function.Injective H) (hV : SetReducible V Y) (hH : ∀ n, SetReducible (H n) V)
    (hpath : ∀ n, PathThrough T (H n))
    (hlink : ∀ n U, SetReducible U V → PathThrough T U →
      (SetReducible U (setJoin (bif n.bodd then P₁ else P₀) (H n)) ↔
        U = H n ∨ U = H (n+1)))
    (p₀ p₁ v : ℕ) (hv : TotalBinary Y v) (hev : indexedSet Y v = V) (hp₀ : TotalBinary Y p₀) (hp₁ : TotalBinary Y p₁)
    (he₀ : indexedSet Y p₀ = P₀) (he₁ : indexedSet Y p₁ = P₁)
    (path : ℕ → Bool) (diff : ℕ × ℕ → Bool)
    (hp : ComputableIn {oracle (jumpOracle 2 Y)} path)
    (hd : ComputableIn {oracle (jumpOracle 2 Y)} diff)
    (hpt : ∀ e, path e = true ↔ TotalBinary Y e ∧ PathThrough T (indexedSet Y e))
    (hdt : ∀ e f, TotalBinary Y e → TotalBinary Y f →
      (diff (e,f) = true ↔ indexedSet Y e ≠ indexedSet Y f)) :
    ∃ s : ℕ → ℕ, ComputableIn {oracle (jumpOracle 2 Y)} s ∧
      ∀ n, TotalBinary Y (s n) ∧ indexedSet Y (s n) = H n := by
  obtain ⟨kernel,hk,hkt⟩ := exists_orderKernel Y
  let R := chainSearchTest p₀ p₁ v path diff kernel
  have hR : ComputableIn {oracle (jumpOracle 2 Y)} R :=
    computableIn_chainSearchTest p₀ p₁ v hp hd hk
  let semantic (e : ℕ) : ℕ × (Prop × Set ℕ) :=
    (chainStage e,(TotalBinary Y (chainIndex e),indexedSet Y (chainIndex e)))
  let target (n : ℕ) : ℕ × (Prop × Set ℕ) := (n,(True,H n))
  have metadata (n e : ℕ) (h : semantic e = target n) :
      chainStage e = n ∧ TotalBinary Y (chainIndex e) ∧
        indexedSet Y (chainIndex e) = H n := by
    have ha := congrArg Prod.fst h
    have hb := congrArg (fun x : ℕ × (Prop × Set ℕ) => x.2.1) h
    have hc := congrArg (fun x : ℕ × (Prop × Set ℕ) => x.2.2) h
    exact ⟨ha, hb.mpr trivial, hc⟩
  have joinSpec (e n : ℕ) (hn : chainStage e = n)
      (hv : TotalBinary Y (chainIndex e)) (he : indexedSet Y (chainIndex e) = H n) :
      TotalBinary Y (joinIndex ((bif (chainStage e).bodd then p₁ else p₀),chainIndex e)) ∧
      indexedSet Y (joinIndex ((bif (chainStage e).bodd then p₁ else p₀),chainIndex e)) =
        setJoin (bif n.bodd then P₁ else P₀) (H n) := by
    rw [hn]
    cases n.bodd <;> simp only [Bool.cond_false, Bool.cond_true]
    · exact ⟨totalBinary_joinIndex Y p₀ _ hp₀ hv, by rw [indexedSet_joinIndex,he₀,he]⟩
    · exact ⟨totalBinary_joinIndex Y p₁ _ hp₁ hv, by rw [indexedSet_joinIndex,he₁,he]⟩
  obtain ⟨start,hstart,hstartSet⟩ := exists_totalBinary_index ((hH 0).trans hV)
  let seed := Nat.pair 0 (Nat.pair start 0)
  have hseed : semantic seed = target 0 := by
    simp [semantic,target,seed,chainStage,chainIndex,hstartSet,hstart]
  have ready : ∀ n e, semantic e = target n → ∃ j, R (e,j) = true := by
    intro n e he
    obtain ⟨hn,hvalid,hset⟩ := metadata n e he
    obtain ⟨i,hi,hiSet⟩ := exists_totalBinary_index ((hH (n+1)).trans hV)
    obtain ⟨hjvalid,hjset⟩ := joinSpec e n hn hvalid hset
    have hred : SetReducible (indexedSet Y i)
        (indexedSet Y (joinIndex ((bif (chainStage e).bodd then p₁ else p₀),chainIndex e))) := by
      rw [hiSet,hjset]
      exact (hlink n (H (n+1)) (hH _) (hpath _)).mpr (Or.inr rfl)
    have hbelow : SetReducible (indexedSet Y i) (indexedSet Y v) := by
      rw [hiSet,hev]
      exact hH _
    obtain ⟨kv,hkv⟩ := (indexedSet_reducible_iff Y i v hi hv).mp hbelow
    obtain ⟨k,hk'⟩ := (indexedSet_reducible_iff Y _ _ hi hjvalid).mp hred
    have hneq : indexedSet Y i ≠ indexedSet Y (chainIndex e) := by
      rw [hiSet,hset]
      intro h
      have := hinj h
      omega
    refine ⟨Nat.pair (n+1) (Nat.pair i (Nat.pair k kv)),?_⟩
    simp only [R,chainSearchTest,chainStage,chainIndex,chainWitness,chainBoundWitness,Nat.unpair_pair,
      Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨by simpa [chainStage] using hn.symm,
      (hpt i).mpr ⟨hi,hiSet ▸ hpath _⟩,(hdt i _ hi hvalid).mpr hneq,
      (hkt _ _ k).mpr hk',(hkt _ _ kv).mpr hkv⟩
  have sound : ∀ n e j, semantic e = target n → R (e,j) = true →
      semantic j = target (n+1) := by
    intro n e j he hr
    obtain ⟨hn,hvalid,hset⟩ := metadata n e he
    obtain ⟨hstage,hpj,hdj,hkj,hkvj⟩ := by
      simpa only [R,chainSearchTest,Bool.and_eq_true,decide_eq_true_eq] using hr
    obtain ⟨hjvalid,hjpath⟩ := (hpt _).mp hpj
    have hneq := (hdt _ _ hjvalid hvalid).mp hdj
    obtain ⟨hjoin,hjoinSet⟩ := joinSpec e n hn hvalid hset
    have hred := (indexedSet_reducible_iff Y _ _ hjvalid hjoin).mpr
      ⟨chainWitness j,(hkt _ _ _).mp hkj⟩
    rw [hjoinSet] at hred
    have hbelow := (indexedSet_reducible_iff Y _ v hjvalid hv).mpr
      ⟨chainBoundWitness j,(hkt _ _ _).mp hkvj⟩
    rw [hev] at hbelow
    have hnext := (hlink n _ hbelow hjpath).mp hred
    have hjset : indexedSet Y (chainIndex j) = H (n+1) :=
      hnext.resolve_left (by simpa [hset] using hneq)
    apply Prod.ext
    · exact hstage.trans (congrArg (· + 1) hn)
    · apply Prod.ext
      · exact propext ⟨fun _ => trivial,fun _ => hjvalid⟩
      · exact hjset
  obtain ⟨names,hnames,_,_,hsem⟩ :=
    exists_computable_successor_names hR target semantic seed hseed ready sound
  refine ⟨fun n => chainIndex (names n),
    computableIn_comp_general primrec_chainIndex.computableIn hnames,?_⟩
  intro n
  exact (metadata n (names n) (hsem n)).2


/-- An explicitly realized positive paired path chain below V has one sequence of actual Y-program
indices computable in Y's second jump, whenever V ≤ Y. The parameters P₀ and P₁ need only lie
below Y. Both positive reduction witnesses (to the selected join and to V) are searched together
with the next candidate. This constructs uniform names, not the supplied chain or order codes. -/
theorem exists_positiveChain_names
    (Y V P₀ P₁ : Set ℕ) (T : Set (List Bool))
    (hT : ComputableIn {oracle Y} (fun w => decide (w ∈ T)))
    (hV : SetReducible V Y)
    (hP₀ : SetReducible P₀ Y) (hP₁ : SetReducible P₁ Y)
    (H : ℕ → Set ℕ) (hinj : Function.Injective H)
    (hH : ∀ n, SetReducible (H n) V) (hpath : ∀ n, PathThrough T (H n))
    (h₀ : ∀ j U, SetReducible U V → PathThrough T U →
      (SetReducible U (setJoin P₀ (H (2*j))) ↔ U = H (2*j) ∨ U = H (2*j+1)))
    (h₁ : ∀ j U, SetReducible U V → PathThrough T U →
      (SetReducible U (setJoin P₁ (H (2*j+1))) ↔ U = H (2*j+1) ∨ U = H (2*j+2))) :
    ∃ s : ℕ → ℕ, ComputableIn {oracle (jumpOracle 2 Y)} s ∧
      ∀ n, TotalBinary Y (s n) ∧ indexedSet Y (s n) = H n := by
  obtain ⟨p₀,hp₀,he₀⟩ := exists_totalBinary_index hP₀
  obtain ⟨p₁,hp₁,he₁⟩ := exists_totalBinary_index hP₁
  obtain ⟨v,hv,hev⟩ := exists_totalBinary_index hV
  obtain ⟨diff,hd,hdt⟩ := exists_indexDisagreementDecision Y
  exact exists_positiveChain_names_of_tests Y V P₀ P₁ T H hinj hV hH hpath
    (positiveChain_link V P₀ P₁ T H h₀ h₁) p₀ p₁ v hv hev hp₀ hp₁ he₀ he₁
    (fun e => decide (TotalBinary Y e ∧ PathThrough T (indexedSet Y e))) diff
    (computableIn_guardedPathTest Y T hT)
    (computableIn_of_setReducible (setReducible_jump (setJump Y)) hd)
    (fun _ => decide_eq_true_iff) hdt

end
end TuringJump.Coding
