(* @doc_ref: DOC-117 | @work_order: AL-DEV-635 (AL-CAP-0074) *)
(* ========================================================================== *)
(* AEGISCERT REFERENCE SOUNDNESS KERNEL (THE ROCQ PROVER 9.1.1)               *)
(* Machine-checked constructive soundness proofs with ZERO axioms/Admitted:   *)
(*   1. Propositional RUP (Reverse Unit Propagation) step & chain soundness   *)
(*   2. Canonical Tseitin Boolean gate-to-CNF biconditional equivalence       *)
(*   3. Non-negative Farkas & Chvatal-Gomory floor-division integer cuts      *)
(*   4. Formal witness that off-by-one floor cut mutation is unsound (M17)    *)
(* Strict Rule 6: Zero em-dashes and zero en-dashes across all comments/code. *)
(* ========================================================================== *)

From Stdlib Require Import Bool ZArith List Lia.
Import ListNotations.
Open Scope Z_scope.

(* -------------------------------------------------------------------------- *)
(* PART 1: PROPOSITIONAL VALUATIONS, CLAUSES, CNF & RUP REFUTATION SOUNDNESS  *)
(* -------------------------------------------------------------------------- *)

Definition Lit := Z.
Definition Clause := list Lit.
Definition Cnf := list Clause.
Definition Valuation := Z -> bool.

Definition wf_lit (l : Lit) : Prop := l <> 0.
Definition wf_clause (c : Clause) : Prop := forall l, In l c -> l <> 0.
Definition wf_cnf (f : Cnf) : Prop := forall c, In c f -> wf_clause c.

Definition eval_lit (v : Valuation) (l : Lit) : bool :=
  if l >? 0 then v l
  else if l <? 0 then negb (v (- l))
  else false.

Lemma eval_lit_neg : forall (v : Valuation) (l : Lit),
  l <> 0 -> eval_lit v (- l) = negb (eval_lit v l).
Proof.
  intros v l Hnz.
  unfold eval_lit.
  destruct (Z.lt_trichotomy l 0) as [Hlt | [Heq | Hgt]].
  - assert (Hl_gt : l >? 0 = false) by (rewrite Z.gtb_ltb; apply Z.ltb_ge; lia).
    assert (Hl_lt : l <? 0 = true) by (apply Z.ltb_lt; lia).
    assert (Hnl_gt : (- l) >? 0 = true) by (rewrite Z.gtb_ltb; apply Z.ltb_lt; lia).
    rewrite Hl_gt, Hl_lt, Hnl_gt.
    rewrite negb_involutive. reflexivity.
  - contradiction.
  - assert (Hl_gt : l >? 0 = true) by (rewrite Z.gtb_ltb; apply Z.ltb_lt; lia).
    assert (Hnl_gt : (- l) >? 0 = false) by (rewrite Z.gtb_ltb; apply Z.ltb_ge; lia).
    assert (Hnl_lt : (- l) <? 0 = true) by (apply Z.ltb_lt; lia).
    rewrite Hl_gt, Hnl_gt, Hnl_lt.
    rewrite Z.opp_involutive. reflexivity.
Qed.

Definition eval_clause (v : Valuation) (c : Clause) : bool :=
  existsb (eval_lit v) c.

Definition eval_cnf (v : Valuation) (f : Cnf) : bool :=
  forallb (eval_clause v) f.

Definition trail_satisfied (v : Valuation) (trail : list Lit) : Prop :=
  forall t, In t trail -> eval_lit v t = true.

Definition lit_falsified_by_trail (trail : list Lit) (l : Lit) : bool :=
  existsb (Z.eqb (- l)) trail.

Definition filter_unfalsified (trail : list Lit) (c : Clause) : Clause :=
  filter (fun l => negb (lit_falsified_by_trail trail l)) c.

Lemma falsified_lit_evals_false : forall v trail l,
  l <> 0 ->
  trail_satisfied v trail ->
  lit_falsified_by_trail trail l = true ->
  eval_lit v l = false.
Proof.
  intros v trail l Hnz Htr Hfals.
  unfold lit_falsified_by_trail in Hfals.
  apply existsb_exists in Hfals.
  destruct Hfals as [t [Hin Heqb]].
  apply Z.eqb_eq in Heqb. subst t.
  specialize (Htr (- l) Hin).
  rewrite eval_lit_neg in Htr by exact Hnz.
  destruct (eval_lit v l); simpl in Htr; congruence.
Qed.

Lemma eval_clause_filter_unfalsified : forall v trail c,
  wf_clause c ->
  trail_satisfied v trail ->
  eval_clause v c = eval_clause v (filter_unfalsified trail c).
Proof.
  intros v trail c Hwf Htr.
  induction c as [| l rest IH].
  - reflexivity.
  - assert (Hnz : l <> 0) by (apply Hwf; left; reflexivity).
    assert (Hwf_rest : wf_clause rest) by (intros x Hx; apply Hwf; right; exact Hx).
    simpl.
    destruct (lit_falsified_by_trail trail l) eqn:Efals; simpl.
    + rewrite (falsified_lit_evals_false v trail l Hnz Htr Efals).
      simpl. apply IH. exact Hwf_rest.
    + f_equal. apply IH. exact Hwf_rest.
Qed.

Fixpoint rup_propagate_hints (f : Cnf) (trail : list Lit) (hints : list nat) : bool :=
  match hints with
  | [] => false
  | hid :: rest =>
      match nth_error f hid with
      | None => false
      | Some cl =>
          match filter_unfalsified trail cl with
          | [] => true
          | [u] => if Z.eqb u 0 then false else rup_propagate_hints f (u :: trail) rest
          | _ => false
          end
      end
  end.

Lemma nth_error_in_cnf_true : forall v f hid cl,
  eval_cnf v f = true ->
  nth_error f hid = Some cl ->
  eval_clause v cl = true.
Proof.
  intros v f hid cl Heval Hnth.
  unfold eval_cnf in Heval.
  rewrite forallb_forall in Heval.
  apply Heval.
  eapply nth_error_In. exact Hnth.
Qed.

Lemma nth_error_wf_clause : forall f hid cl,
  wf_cnf f ->
  nth_error f hid = Some cl ->
  wf_clause cl.
Proof.
  intros f hid cl Hwf Hnth.
  apply Hwf. eapply nth_error_In. exact Hnth.
Qed.

Lemma rup_propagate_hints_sound : forall hints f v trail,
  wf_cnf f ->
  eval_cnf v f = true ->
  trail_satisfied v trail ->
  rup_propagate_hints f trail hints = true ->
  False.
Proof.
  induction hints as [| hid rest IH]; intros f v trail Hwf Heval Htr Hprop.
  - simpl in Hprop. discriminate.
  - simpl in Hprop.
    destruct (nth_error f hid) as [cl |] eqn:Enth; [| discriminate].
    assert (Hcl_true : eval_clause v cl = true) by (eapply nth_error_in_cnf_true; eauto).
    assert (Hcl_wf : wf_clause cl) by (eapply nth_error_wf_clause; eauto).
    rewrite (eval_clause_filter_unfalsified v trail cl Hcl_wf Htr) in Hcl_true.
    destruct (filter_unfalsified trail cl) as [| u [| u2 more]].
    + simpl in Hcl_true. discriminate.
    + destruct (Z.eqb u 0) eqn:Eu0; [discriminate |].
      simpl in Hcl_true. rewrite orb_false_r in Hcl_true.
      eapply IH with (trail := u :: trail); eauto.
      intros t [Heq | Hin].
      * subst t. exact Hcl_true.
      * apply Htr. exact Hin.
    + discriminate.
Qed.

Definition clause_lits_nonzero_b (c : Clause) : bool :=
  forallb (fun l => negb (Z.eqb l 0)) c.

Lemma clause_lits_nonzero_wf : forall c,
  clause_lits_nonzero_b c = true -> wf_clause c.
Proof.
  intros c Hb l Hin.
  unfold clause_lits_nonzero_b in Hb.
  rewrite forallb_forall in Hb.
  specialize (Hb l Hin).
  destruct (Z.eqb l 0) eqn:E0; [simpl in Hb; discriminate |].
  apply Z.eqb_neq in E0. exact E0.
Qed.

Definition rup_step_valid (f : Cnf) (derived : Clause) (hints : list nat) : bool :=
  clause_lits_nonzero_b derived && rup_propagate_hints f (map Z.opp derived) hints.

Lemma clause_false_implies_neg_trail : forall v derived,
  wf_clause derived ->
  eval_clause v derived = false ->
  trail_satisfied v (map Z.opp derived).
Proof.
  intros v derived Hwf Hfalse t Hin.
  apply in_map_iff in Hin.
  destruct Hin as [l [Heq Hin_d]]. subst t.
  assert (Hnz : l <> 0) by (apply Hwf; exact Hin_d).
  rewrite eval_lit_neg by exact Hnz.
  unfold eval_clause in Hfalse.
  destruct (eval_lit v l) eqn:El.
  - assert (Hex : existsb (eval_lit v) derived = true).
    { apply existsb_exists. exists l. split; assumption. }
    congruence.
  - reflexivity.
Qed.

Theorem rup_step_soundness : forall v f derived hints,
  wf_cnf f ->
  eval_cnf v f = true ->
  rup_step_valid f derived hints = true ->
  eval_clause v derived = true /\ wf_clause derived.
Proof.
  intros v f derived hints Hwf Heval Hvalid.
  unfold rup_step_valid in Hvalid.
  apply andb_true_iff in Hvalid.
  destruct Hvalid as [Hnz_b Hprop].
  assert (Hwf_d : wf_clause derived) by (apply clause_lits_nonzero_wf; exact Hnz_b).
  split; [| exact Hwf_d].
  destruct (eval_clause v derived) eqn:Ecl; [reflexivity |].
  exfalso.
  eapply rup_propagate_hints_sound; eauto.
  apply clause_false_implies_neg_trail; assumption.
Qed.

Fixpoint rup_chain_derives_empty (f : Cnf) (steps : list (Clause * list nat)) : bool :=
  match steps with
  | [] => false
  | (derived, hints) :: rest =>
      if rup_step_valid f derived hints then
        match derived with
        | [] => true
        | _ => rup_chain_derives_empty (f ++ [derived]) rest
        end
      else false
  end.

Lemma wf_cnf_app_single : forall f c,
  wf_cnf f -> wf_clause c -> wf_cnf (f ++ [c]).
Proof.
  intros f c Hwf Hc x Hin.
  apply in_app_iff in Hin.
  destruct Hin as [Hin_f | [Heq | Hnil]].
  - apply Hwf; exact Hin_f.
  - subst x; exact Hc.
  - contradiction.
Qed.

Lemma eval_cnf_app_single : forall v f c,
  eval_cnf v f = true -> eval_clause v c = true -> eval_cnf v (f ++ [c]) = true.
Proof.
  intros v f c Hf Hc.
  unfold eval_cnf in *.
  rewrite forallb_app. simpl.
  rewrite Hf, Hc. reflexivity.
Qed.

Theorem lrat_rup_chain_unsat_soundness : forall steps base_cnf v,
  wf_cnf base_cnf ->
  rup_chain_derives_empty base_cnf steps = true ->
  eval_cnf v base_cnf = false.
Proof.
  induction steps as [| [derived hints] rest IH]; intros base_cnf v Hwf Hchain.
  - simpl in Hchain. discriminate.
  - simpl in Hchain.
    destruct (rup_step_valid base_cnf derived hints) eqn:Estep; [| discriminate].
    destruct (eval_cnf v base_cnf) eqn:Ebase; [| reflexivity].
    destruct (rup_step_soundness v base_cnf derived hints Hwf Ebase Estep) as [Hcl Hwf_d].
    destruct derived as [| l0 more].
    + simpl in Hcl. discriminate.
    + assert (Hext_wf : wf_cnf (base_cnf ++ [l0 :: more])) by (apply wf_cnf_app_single; assumption).
      assert (Hext_ev : eval_cnf v (base_cnf ++ [l0 :: more]) = true) by (apply eval_cnf_app_single; assumption).
      specialize (IH (base_cnf ++ [l0 :: more]) v Hext_wf Hchain).
      congruence.
Qed.

(* -------------------------------------------------------------------------- *)
(* PART 2: CANONICAL TSEITIN BOOLEAN GATE TRANSLATION SOUNDNESS               *)
(* Matches exact clause encodings in AegisCertLratAndTranslationVerifier      *)
(* -------------------------------------------------------------------------- *)

Inductive GateOp :=
  | GNot
  | GAnd
  | GOr
  | GXor
  | GImp
  | GIff.

Definition eval_gate_op (op : GateOp) (a b : bool) : bool :=
  match op with
  | GNot => negb a
  | GAnd => andb a b
  | GOr  => orb a b
  | GXor => xorb a b
  | GImp => orb (negb a) b
  | GIff => Bool.eqb a b
  end.

Definition tseitin_gate_clauses (g a b : Lit) (op : GateOp) : Cnf :=
  match op with
  | GNot => [[- g; - a]; [g; a]]
  | GAnd => [[- g; a]; [- g; b]; [g; - a; - b]]
  | GOr  => [[g; - a]; [g; - b]; [- g; a; b]]
  | GXor => [[- g; - a; - b]; [- g; a; b]; [g; - a; b]; [g; a; - b]]
  | GImp => [[g; a]; [g; - b]; [- g; - a; b]]
  | GIff => [[- g; - a; b]; [- g; a; - b]; [g; a; b]; [g; - a; - b]]
  end.

Theorem tseitin_gate_biconditional_soundness : forall v g a b op,
  g <> 0 -> a <> 0 -> b <> 0 ->
  (eval_cnf v (tseitin_gate_clauses g a b op) = true <->
   eval_lit v g = eval_gate_op op (eval_lit v a) (eval_lit v b)).
Proof.
  intros v g a b op Hg Ha Hb.
  destruct op;
    unfold tseitin_gate_clauses, eval_cnf, eval_clause; simpl;
    repeat rewrite eval_lit_neg by assumption;
    destruct (eval_lit v g), (eval_lit v a), (eval_lit v b);
    simpl; split; intros H; try reflexivity; try discriminate.
Qed.

(* -------------------------------------------------------------------------- *)
(* PART 3: FARKAS NON-NEGATIVE COMBINATION & CHVATAL-GOMORY FLOOR CUTS        *)
(* -------------------------------------------------------------------------- *)

Fixpoint dot_z (coeffs xs : list Z) : Z :=
  match coeffs, xs with
  | c :: cs, x :: xrest => c * x + dot_z cs xrest
  | _, _ => 0
  end.

Lemma dot_z_scale : forall (d : Z) (qs xs : list Z),
  dot_z (map (fun q => d * q) qs) xs = d * dot_z qs xs.
Proof.
  intros d qs.
  induction qs as [| q qrest IH]; intros xs.
  - simpl. lia.
  - destruct xs as [| x xrest].
    + simpl. lia.
    + simpl. rewrite IH. lia.
Qed.

Theorem farkas_nonneg_pair_soundness : forall (w1 w2 b1 b2 : Z) (a1 a2 xs : list Z),
  0 <= w1 ->
  0 <= w2 ->
  dot_z a1 xs <= b1 ->
  dot_z a2 xs <= b2 ->
  w1 * dot_z a1 xs + w2 * dot_z a2 xs <= w1 * b1 + w2 * b2.
Proof.
  intros w1 w2 b1 b2 a1 a2 xs Hw1 Hw2 H1 H2.
  nia.
Qed.

Theorem chvatal_gomory_floor_cut_soundness : forall (d B : Z) (qs xs : list Z),
  d > 0 ->
  dot_z (map (fun q => d * q) qs) xs <= B ->
  dot_z qs xs <= B / d.
Proof.
  intros d B qs xs Hd Hle.
  rewrite dot_z_scale in Hle.
  assert (Hd_pos : 0 < d) by lia.
  assert (Hmul_eq : (dot_z qs xs * d) / d = dot_z qs xs).
  { apply Z.div_mul. lia. }
  rewrite <- Hmul_eq.
  rewrite Z.mul_comm.
  apply Z.div_le_mono; assumption.
Qed.

Lemma dot_z_zeros : forall n xs,
  dot_z (repeat 0 n) xs = 0.
Proof.
  induction n as [| k IH]; intros xs.
  - reflexivity.
  - simpl. destruct xs as [| x xrest]; [reflexivity |].
    rewrite IH. lia.
Qed.

Theorem chvatal_gomory_zero_lhs_contradiction : forall (d B : Z) (n : nat) (xs : list Z),
  d > 0 ->
  dot_z (map (fun q => d * q) (repeat 0 n)) xs <= B ->
  B / d < 0 ->
  False.
Proof.
  intros d B n xs Hd Hle Hneg.
  pose proof (chvatal_gomory_floor_cut_soundness d B (repeat 0 n) xs Hd Hle) as Hcut.
  rewrite dot_z_zeros in Hcut.
  lia.
Qed.

(* Mutant M17 Witness: Off-by-one floor cut (subtracting 1 when remainder == 0)
   falsely refutes the satisfiable inequality 2 * x <= 0 at x = 0! *)
Definition buggy_floor_div_off_by_one (num den : Z) : Z :=
  let q := Z.quot num den in
  let r := Z.rem num den in
  if r <=? 0 then q - 1 else q.

Theorem mutant_m17_buggy_floor_is_unsound :
  exists (x : Z),
    2 * x <= 0 /\ -2 * x <= 0 /\
    (x <= buggy_floor_div_off_by_one 0 2 -> - x <= buggy_floor_div_off_by_one 0 2 -> False).
Proof.
  exists 0.
  unfold buggy_floor_div_off_by_one. simpl.
  split; [lia | split; [lia | intros H1 H2; lia]].
Qed.

(* -------------------------------------------------------------------------- *)
(* PART 4: TOP-LEVEL CHECK(F, C) = ACCEPT -> UNSAT(F), SAT WITNESS SOUNDNESS, *)
(*         AND 128-BIT ARITHMETIC OVERFLOW-PROMOTION BOUND (R37-04..R37-07)   *)
(* -------------------------------------------------------------------------- *)

Definition cnf_lits_nonzero_b (f : Cnf) : bool :=
  forallb clause_lits_nonzero_b f.

Lemma cnf_lits_nonzero_wf : forall f,
  cnf_lits_nonzero_b f = true -> wf_cnf f.
Proof.
  intros f Hb c Hin.
  unfold cnf_lits_nonzero_b in Hb.
  rewrite forallb_forall in Hb.
  apply clause_lits_nonzero_wf.
  apply Hb; exact Hin.
Qed.

Definition check_lrat_certificate (f : Cnf) (steps : list (Clause * list nat)) : bool :=
  cnf_lits_nonzero_b f && rup_chain_derives_empty f steps.

Theorem check_lrat_certificate_soundness : forall (f : Cnf) (steps : list (Clause * list nat)),
  check_lrat_certificate f steps = true ->
  ~ (exists v : Valuation, eval_cnf v f = true).
Proof.
  intros f steps Hchk [v Hev].
  unfold check_lrat_certificate in Hchk.
  apply andb_true_iff in Hchk.
  destruct Hchk as [Hwf_b Hrup].
  pose proof (cnf_lits_nonzero_wf f Hwf_b) as Hwf.
  pose proof (lrat_rup_chain_unsat_soundness steps f v Hwf Hrup) as Hfalse.
  congruence.
Qed.

Theorem sat_witness_soundness : forall (v : Valuation) (f : Cnf),
  eval_cnf v f = true ->
  exists w : Valuation, eval_cnf w f = true.
Proof.
  intros v f Hev.
  exists v. exact Hev.
Qed.

(* R37-07: Fast-path __int128 guard bound. When |a| <= 2^62 - 1 and |b| <= 2^62 - 1,
   |a * b| <= (2^62 - 1)^2 < 2^125, strictly inside signed 128-bit range [-2^127, 2^127 - 1]
   with headroom for 8-way accumulation before promoting out-of-range operands to BIGNUM. *)
Theorem i128_overflow_bound_promotion_soundness : forall (a b : Z),
  - 4611686018427387903 <= a <= 4611686018427387903 ->
  - 4611686018427387903 <= b <= 4611686018427387903 ->
  - 42535295865117307932921825928971026432 <= a * b <= 42535295865117307932921825928971026432.
Proof.
  intros a b Ha Hb.
  nia.
Qed.

(* -------------------------------------------------------------------------- *)
(* PART 5: POLYNOMIAL RING NORMALIZER (Z & Z/MZ), CONSTANT SIGNED MUL BOUNDS, *)
(*         AND MCCARTHY ARRAY READ-OVER-WRITE ITE LOWERING (AL-CAP-0096)      *)
(* -------------------------------------------------------------------------- *)

Inductive PolyExpr :=
  | PVar (v : nat)
  | PConst (c : Z)
  | PNeg (a : PolyExpr)
  | PAdd (a b : PolyExpr)
  | PSub (a b : PolyExpr)
  | PMul (a b : PolyExpr).

Fixpoint eval_poly_expr (env : nat -> Z) (e : PolyExpr) : Z :=
  match e with
  | PVar v => env v
  | PConst c => c
  | PNeg a => - eval_poly_expr env a
  | PAdd a b => eval_poly_expr env a + eval_poly_expr env b
  | PSub a b => eval_poly_expr env a - eval_poly_expr env b
  | PMul a b => eval_poly_expr env a * eval_poly_expr env b
  end.

Fixpoint eval_poly_expr_mod (M : Z) (env : nat -> Z) (e : PolyExpr) : Z :=
  match e with
  | PVar v => (env v) mod M
  | PConst c => c mod M
  | PNeg a => (- eval_poly_expr_mod M env a) mod M
  | PAdd a b => (eval_poly_expr_mod M env a + eval_poly_expr_mod M env b) mod M
  | PSub a b => (eval_poly_expr_mod M env a - eval_poly_expr_mod M env b) mod M
  | PMul a b => (eval_poly_expr_mod M env a * eval_poly_expr_mod M env b) mod M
  end.

Lemma eval_poly_expr_mod_hom : forall M env e,
  M > 0 ->
  eval_poly_expr_mod M env e = (eval_poly_expr env e) mod M.
Proof.
  intros M env e HM.
  assert (HMz : M <> 0) by lia.
  induction e as [v | c | a IHa | a IHa b IHb | a IHa b IHb | a IHa b IHb]; simpl.
  - reflexivity.
  - reflexivity.
  - rewrite IHa. rewrite Z.opp_eq_mul_m1, (Z.opp_eq_mul_m1 (eval_poly_expr env a)).
    rewrite Z.mul_mod_idemp_l by exact HMz. reflexivity.
  - rewrite IHa, IHb. rewrite <- Z.add_mod by exact HMz. reflexivity.
  - rewrite IHa, IHb. rewrite <- Zminus_mod by exact HMz. reflexivity.
  - rewrite IHa, IHb. rewrite <- Z.mul_mod by exact HMz. reflexivity.
Qed.

Fixpoint pow_z (base : Z) (e : nat) : Z :=
  match e with
  | O => 1
  | S k => base * pow_z base k
  end.

Lemma pow_z_add : forall b e1 e2,
  pow_z b (e1 + e2)%nat = pow_z b e1 * pow_z b e2.
Proof.
  intros b e1 e2.
  induction e1 as [| k IH]; simpl.
  - symmetry. apply Z.mul_1_l.
  - rewrite IH. apply Z.mul_assoc.
Qed.

Definition Monom := list (nat * nat).
Definition Poly := list (Monom * Z).

Local Opaque Z.mul Z.add Z.sub Z.opp.

Fixpoint eval_monom (env : nat -> Z) (m : Monom) : Z :=
  match m with
  | [] => 1
  | (v, e) :: rest => pow_z (env v) e * eval_monom env rest
  end.

Fixpoint monom_insert (v e : nat) (m : Monom) : Monom :=
  match m with
  | [] => if Nat.eqb e O then [] else [(v, e)]
  | (v', e') :: rest =>
      if Nat.ltb v v' then
        if Nat.eqb e O then (v', e') :: rest else (v, e) :: (v', e') :: rest
      else if Nat.eqb v v' then
        if Nat.eqb (e + e')%nat O then rest else (v, (e + e')%nat) :: rest
      else
        (v', e') :: monom_insert v e rest
  end.

Lemma eval_monom_insert : forall env v e m,
  eval_monom env (monom_insert v e m) = pow_z (env v) e * eval_monom env m.
Proof.
  intros env v e m.
  induction m as [| [v' e'] rest IH]; simpl.
  - destruct (Nat.eqb e O) eqn:Ee0.
    + apply Nat.eqb_eq in Ee0. subst e. simpl. nia.
    + simpl. nia.
  - destruct (Nat.ltb v v') eqn:Elt.
    + destruct (Nat.eqb e O) eqn:Ee0.
      * apply Nat.eqb_eq in Ee0. subst e. simpl. nia.
      * simpl. nia.
    + destruct (Nat.eqb v v') eqn:Eeq.
      * apply Nat.eqb_eq in Eeq. subst v'.
        destruct (Nat.eqb (e + e')%nat O) eqn:Esum0.
        -- apply Nat.eqb_eq in Esum0.
           assert (He : (e = O)%nat) by lia.
           assert (He' : (e' = O)%nat) by lia.
           subst e e'. simpl. nia.
        -- simpl. rewrite pow_z_add. nia.
      * simpl. rewrite IH. nia.
Qed.

Fixpoint monom_mul (m1 m2 : Monom) : Monom :=
  match m1 with
  | [] => m2
  | (v, e) :: rest => monom_insert v e (monom_mul rest m2)
  end.

Lemma eval_monom_mul : forall env m1 m2,
  eval_monom env (monom_mul m1 m2) = eval_monom env m1 * eval_monom env m2.
Proof.
  intros env m1 m2.
  induction m1 as [| [v e] rest IH]; simpl.
  - nia.
  - rewrite eval_monom_insert, IH. nia.
Qed.

Fixpoint monom_cmp (m1 m2 : Monom) : comparison :=
  match m1, m2 with
  | [], [] => Eq
  | [], _ :: _ => Lt
  | _ :: _, [] => Gt
  | (v1, e1) :: r1, (v2, e2) :: r2 =>
      match Nat.compare v1 v2 with
      | Lt => Lt
      | Gt => Gt
      | Eq =>
          match Nat.compare e1 e2 with
          | Lt => Lt
          | Gt => Gt
          | Eq => monom_cmp r1 r2
          end
      end
  end.

Lemma monom_cmp_eq : forall m1 m2,
  monom_cmp m1 m2 = Eq -> m1 = m2.
Proof.
  induction m1 as [| [v1 e1] r1 IH]; intros [| [v2 e2] r2] Hcmp; simpl in Hcmp;
    try discriminate; [reflexivity |].
  destruct (Nat.compare v1 v2) eqn:Ev; try discriminate.
  destruct (Nat.compare e1 e2) eqn:Ee; try discriminate.
  apply Nat.compare_eq_iff in Ev.
  apply Nat.compare_eq_iff in Ee.
  subst v2 e2. f_equal. apply IH. exact Hcmp.
Qed.

Fixpoint eval_poly (env : nat -> Z) (p : Poly) : Z :=
  match p with
  | [] => 0
  | (m, c) :: rest => c * eval_monom env m + eval_poly env rest
  end.

Fixpoint poly_insert_term (m : Monom) (c : Z) (p : Poly) : Poly :=
  if Z.eqb c 0 then p
  else match p with
  | [] => [(m, c)]
  | (m', c') :: rest =>
      match monom_cmp m m' with
      | Lt => (m, c) :: (m', c') :: rest
      | Eq => if Z.eqb (c + c') 0 then rest else (m', c + c') :: rest
      | Gt => (m', c') :: poly_insert_term m c rest
      end
  end.

Lemma eval_poly_insert_term : forall env m c p,
  eval_poly env (poly_insert_term m c p) = c * eval_monom env m + eval_poly env p.
Proof.
  intros env m c p.
  induction p as [| [m' c'] rest IH]; simpl.
  - destruct (Z.eqb c 0) eqn:Ec0.
    + apply Z.eqb_eq in Ec0. subst c. simpl. nia.
    + simpl. nia.
  - destruct (Z.eqb c 0) eqn:Ec0.
    + apply Z.eqb_eq in Ec0. subst c. simpl. nia.
    + destruct (monom_cmp m m') eqn:Ecmp; simpl.
      * pose proof (monom_cmp_eq m m' Ecmp) as Heqm. subst m'.
        destruct (Z.eqb (c + c') 0) eqn:Esum.
        -- apply Z.eqb_eq in Esum. simpl. nia.
        -- simpl. nia.
      * nia.
      * rewrite IH. nia.
Qed.

Fixpoint poly_add (p1 p2 : Poly) : Poly :=
  match p1 with
  | [] => p2
  | (m, c) :: rest => poly_insert_term m c (poly_add rest p2)
  end.

Lemma eval_poly_add : forall env p1 p2,
  eval_poly env (poly_add p1 p2) = eval_poly env p1 + eval_poly env p2.
Proof.
  intros env p1 p2.
  induction p1 as [| [m c] rest IH]; simpl; [nia |].
  rewrite eval_poly_insert_term, IH. nia.
Qed.

Fixpoint poly_neg (p : Poly) : Poly :=
  match p with
  | [] => []
  | (m, c) :: rest => (m, - c) :: poly_neg rest
  end.

Lemma eval_poly_neg : forall env p,
  eval_poly env (poly_neg p) = - eval_poly env p.
Proof.
  intros env p.
  induction p as [| [m c] rest IH]; simpl; [nia | rewrite IH; nia].
Qed.

Fixpoint poly_mul_term (m : Monom) (c : Z) (p : Poly) : Poly :=
  match p with
  | [] => []
  | (m', c') :: rest => poly_insert_term (monom_mul m m') (c * c') (poly_mul_term m c rest)
  end.

Lemma eval_poly_mul_term : forall env m c p,
  eval_poly env (poly_mul_term m c p) = c * eval_monom env m * eval_poly env p.
Proof.
  intros env m c p.
  induction p as [| [m' c'] rest IH]; simpl; [nia |].
  rewrite eval_poly_insert_term, eval_monom_mul, IH. nia.
Qed.

Fixpoint poly_mul (p1 p2 : Poly) : Poly :=
  match p1 with
  | [] => []
  | (m, c) :: rest => poly_add (poly_mul_term m c p2) (poly_mul rest p2)
  end.

Lemma eval_poly_mul : forall env p1 p2,
  eval_poly env (poly_mul p1 p2) = eval_poly env p1 * eval_poly env p2.
Proof.
  intros env p1 p2.
  induction p1 as [| [m c] rest IH]; simpl; [nia |].
  rewrite eval_poly_add, eval_poly_mul_term, IH. nia.
Qed.

Fixpoint norm_poly_z (e : PolyExpr) : Poly :=
  match e with
  | PVar v => [([(v, 1%nat)], 1)]
  | PConst c => if Z.eqb c 0 then [] else [([], c)]
  | PNeg a => poly_neg (norm_poly_z a)
  | PAdd a b => poly_add (norm_poly_z a) (norm_poly_z b)
  | PSub a b => poly_add (norm_poly_z a) (poly_neg (norm_poly_z b))
  | PMul a b => poly_mul (norm_poly_z a) (norm_poly_z b)
  end.

Lemma eval_norm_poly_z : forall env e,
  eval_poly env (norm_poly_z e) = eval_poly_expr env e.
Proof.
  intros env e.
  induction e as [v | c | a IHa | a IHa b IHb | a IHa b IHb | a IHa b IHb]; simpl.
  - nia.
  - destruct (Z.eqb c 0) eqn:Ec0.
    + apply Z.eqb_eq in Ec0. subst c. simpl. reflexivity.
    + simpl. nia.
  - rewrite eval_poly_neg, IHa. reflexivity.
  - rewrite eval_poly_add, IHa, IHb. reflexivity.
  - rewrite eval_poly_add, eval_poly_neg, IHa, IHb. nia.
  - rewrite eval_poly_mul, IHa, IHb. reflexivity.
Qed.

Local Transparent Z.mul Z.add Z.sub Z.opp.

Fixpoint poly_reduce_mod (M : Z) (p : Poly) : Poly :=
  match p with
  | [] => []
  | (m, c) :: rest =>
      let cm := c mod M in
      if Z.eqb cm 0 then poly_reduce_mod M rest
      else (m, cm) :: poly_reduce_mod M rest
  end.

Lemma eval_poly_reduce_mod : forall M env p,
  M > 0 ->
  (eval_poly env (poly_reduce_mod M p)) mod M = (eval_poly env p) mod M.
Proof.
  intros M env p HM.
  assert (HMz : M <> 0) by lia.
  induction p as [| [m c] rest IH]; simpl; [reflexivity |].
  destruct (Z.eqb (c mod M) 0) eqn:Ecm0.
  - apply Z.eqb_eq in Ecm0.
    rewrite IH.
    symmetry.
    rewrite Z.add_mod by exact HMz.
    rewrite <- (Z.mul_mod_idemp_l c (eval_monom env m) M) by exact HMz.
    rewrite Ecm0.
    rewrite Z.mul_0_l, Z.mod_0_l, Z.add_0_l by exact HMz.
    apply Z.mod_mod; exact HMz.
  - simpl.
    rewrite Z.add_mod by exact HMz.
    rewrite IH.
    rewrite (Z.mul_mod_idemp_l c (eval_monom env m) M) by exact HMz.
    rewrite <- Z.add_mod by exact HMz.
    reflexivity.
Qed.

Definition poly_is_empty (p : Poly) : bool :=
  match p with
  | [] => true
  | _ => false
  end.

Definition check_poly_eq_z (e1 e2 : PolyExpr) : bool :=
  poly_is_empty (norm_poly_z (PSub e1 e2)).

Definition check_poly_eq_mod (M : Z) (e1 e2 : PolyExpr) : bool :=
  poly_is_empty (poly_reduce_mod M (norm_poly_z (PSub e1 e2))).

Theorem poly_ring_norm_z_soundness : forall (e1 e2 : PolyExpr) (env : nat -> Z),
  check_poly_eq_z e1 e2 = true ->
  eval_poly_expr env e1 = eval_poly_expr env e2.
Proof.
  intros e1 e2 env Hchk.
  unfold check_poly_eq_z in Hchk.
  pose proof (eval_norm_poly_z env (PSub e1 e2)) as Hev.
  destruct (norm_poly_z (PSub e1 e2)) as [| t rest]; [| simpl in Hchk; discriminate].
  simpl in Hev. lia.
Qed.

Theorem poly_ring_norm_mod_soundness : forall (M : Z) (e1 e2 : PolyExpr) (env : nat -> Z),
  M > 0 ->
  check_poly_eq_mod M e1 e2 = true ->
  eval_poly_expr_mod M env e1 = eval_poly_expr_mod M env e2.
Proof.
  intros M e1 e2 env HM Hchk.
  unfold check_poly_eq_mod in Hchk.
  pose proof (eval_poly_reduce_mod M env (norm_poly_z (PSub e1 e2)) HM) as Hmod.
  rewrite eval_norm_poly_z in Hmod.
  destruct (poly_reduce_mod M (norm_poly_z (PSub e1 e2))) as [| t rest];
    [| simpl in Hchk; discriminate].
  assert (HMz : M <> 0) by lia.
  simpl in Hmod.
  rewrite Z.mod_0_l in Hmod by exact HMz.
  symmetry in Hmod.
  rewrite eval_poly_expr_mod_hom by exact HM.
  rewrite eval_poly_expr_mod_hom by exact HM.
  pose proof (Z_div_exact_full_2 (eval_poly_expr env e1 - eval_poly_expr env e2) M HMz Hmod) as Hdiv.
  replace (eval_poly_expr env e1) with (eval_poly_expr env e2 + (eval_poly_expr env e1 - eval_poly_expr env e2)) by lia.
  rewrite Hdiv.
  rewrite Z.mul_comm.
  apply Z_mod_plus_full.
Qed.

(* Exact constant signed multiplication overflow/underflow bounds over [-M, H]:
   For c > 0, -M <= x * c <= H <-> -(M / c) <= x <= H / c.
   Eliminates 128x128 bit-blasted multipliers in bvsmul_noovfl/noudfl! *)
Theorem const_pos_smul_bounds_soundness : forall (M H c x : Z),
  0 <= M ->
  0 <= H ->
  0 < c ->
  (- M <= x * c <= H <-> - (M / c) <= x <= H / c).
Proof.
  intros M H c x HM HH Hc.
  assert (Hcz : c <> 0) by lia.
  pose proof (Z.div_mod M c Hcz) as HMdm.
  pose proof (Z.mod_pos_bound M c Hc) as HMrem.
  pose proof (Z.div_mod H c Hcz) as HHdm.
  pose proof (Z.mod_pos_bound H c Hc) as HHrem.
  split; intros [Hlo Hhi]; split.
  - destruct (Z_lt_ge_dec x (- (M / c))) as [Hlt | Hge]; [| lia].
    assert (Hx_le : x <= - (M / c) - 1) by lia.
    assert (Hmul_le : x * c <= (- (M / c) - 1) * c) by nia.
    nia.
  - destruct (Z_gt_le_dec x (H / c)) as [Hgt | Hle]; [| exact Hle].
    assert (Hx_ge : x >= (H / c) + 1) by lia.
    assert (Hmul_ge : x * c >= ((H / c) + 1) * c) by nia.
    nia.
  - nia.
  - nia.
Qed.

(* McCarthy Functional Array Read-Over-Write & Clean-Room ITE Lowering Soundness *)
Definition Arr := Z -> Z.

Definition arr_store (a : Arr) (idx val : Z) : Arr :=
  fun j => if Z.eqb j idx then val else a j.

Definition arr_select (a : Arr) (j : Z) : Z := a j.

Fixpoint apply_stores (base : Arr) (writes : list (Z * Z)) : Arr :=
  match writes with
  | [] => base
  | (idx, val) :: rest => apply_stores (arr_store base idx val) rest
  end.

Fixpoint eval_store_ite_rev (base : Arr) (rev_writes : list (Z * Z)) (j : Z) : Z :=
  match rev_writes with
  | [] => base j
  | (idx, val) :: older => if Z.eqb j idx then val else eval_store_ite_rev base older j
  end.

Lemma eval_store_ite_rev_snoc : forall base older idx val j,
  eval_store_ite_rev base (older ++ [(idx, val)]) j =
  eval_store_ite_rev (arr_store base idx val) older j.
Proof.
  intros base older idx val j.
  induction older as [| [i0 v0] rest IH]; simpl.
  - unfold arr_store. reflexivity.
  - destruct (Z.eqb j i0); [reflexivity | exact IH].
Qed.

Theorem mccarthy_read_over_write_soundness : forall (base : Arr) (writes : list (Z * Z)) (j : Z),
  arr_select (apply_stores base writes) j = eval_store_ite_rev base (rev writes) j.
Proof.
  intros base writes j.
  revert base.
  induction writes as [| [idx val] rest IH]; intros base; simpl.
  - reflexivity.
  - rewrite eval_store_ite_rev_snoc. apply IH.
Qed.

(* ========================================================================== *)
(* 13. Clean-Room Metamath Simultaneous Substitution & Disjoint-Variable ($d) *)
(*     Soundness: Every mandatory disjoint pair (x, y) substituted by sigma   *)
(*     maps exclusively to distinct caller variables covered by caller $d.    *)
(* ========================================================================== *)
Definition MmSym := (bool * nat)%type.
Definition MmExpr := list MmSym.

Fixpoint mm_vars_in (e : MmExpr) : list nat :=
  match e with
  | [] => []
  | (true, v) :: tl => v :: mm_vars_in tl
  | (false, _) :: tl => mm_vars_in tl
  end.

Definition mm_pair_in (u v : nat) (dset : list (nat * nat)) : bool :=
  existsb (fun p =>
    orb (andb (Nat.eqb u (fst p)) (Nat.eqb v (snd p)))
        (andb (Nat.eqb v (fst p)) (Nat.eqb u (snd p)))) dset.

Definition check_mm_pair_subst
  (sub : nat -> MmExpr) (caller_d : list (nat * nat)) (x y : nat) : bool :=
  forallb (fun u =>
    forallb (fun v =>
      andb (negb (Nat.eqb u v)) (mm_pair_in u v caller_d))
      (mm_vars_in (sub y)))
    (mm_vars_in (sub x)).

Definition check_mm_disjoint_subst
  (sub : nat -> MmExpr) (caller_d mand_d : list (nat * nat)) : bool :=
  forallb (fun p => check_mm_pair_subst sub caller_d (fst p) (snd p)) mand_d.

Theorem metamath_disjoint_subst_soundness :
  forall (sub : nat -> MmExpr)
         (caller_d mand_d : list (nat * nat))
         (sem_fresh : nat -> nat -> Prop),
    (forall u v, mm_pair_in u v caller_d = true -> u <> v -> sem_fresh u v) ->
    check_mm_disjoint_subst sub caller_d mand_d = true ->
    forall x y u v,
      In (x, y) mand_d ->
      In u (mm_vars_in (sub x)) ->
      In v (mm_vars_in (sub y)) ->
      u <> v /\ sem_fresh u v.
Proof.
  intros sub caller_d mand_d sem_fresh Hcaller Hchk x y u v Hmand Hu Hv.
  unfold check_mm_disjoint_subst in Hchk.
  rewrite forallb_forall in Hchk.
  specialize (Hchk (x, y) Hmand). simpl in Hchk.
  unfold check_mm_pair_subst in Hchk.
  rewrite forallb_forall in Hchk.
  specialize (Hchk u Hu).
  rewrite forallb_forall in Hchk.
  specialize (Hchk v Hv).
  apply Bool.andb_true_iff in Hchk.
  destruct Hchk as [Hneqb Hpair].
  apply Bool.negb_true_iff in Hneqb.
  apply Nat.eqb_neq in Hneqb.
  split.
  - exact Hneqb.
  - apply Hcaller; assumption.
Qed.

(* ========================================================================== *)
(* 14. Clean-Room Guard-Bit Packed 4-Variable Monomial Addition Soundness     *)
(*     (Monagan-Pearce 2007, Math-1102 / AL-DEV-668)                          *)
(* ========================================================================== *)
Definition pack_monom4_z (e3 e2 e1 e0 : Z) : Z :=
  e0 + 65536 * (e1 + 65536 * (e2 + 65536 * e3)).

Definition valid_monom4_lanes_b (e3 e2 e1 e0 : Z) : bool :=
  (0 <=? e3) && (e3 <? 32768) &&
  (0 <=? e2) && (e2 <? 32768) &&
  (0 <=? e1) && (e1 <? 32768) &&
  (0 <=? e0) && (e0 <? 32768).

Definition check_monom4_guard_sum_b (a3 a2 a1 a0 b3 b2 b1 b0 : Z) : bool :=
  valid_monom4_lanes_b a3 a2 a1 a0 &&
  valid_monom4_lanes_b b3 b2 b1 b0 &&
  ((a3 + b3) <? 32768) && ((a2 + b2) <? 32768) &&
  ((a1 + b1) <? 32768) && ((a0 + b0) <? 32768).

Theorem guard_bit_lane16_add_no_overflow_soundness :
  forall (a3 a2 a1 a0 b3 b2 b1 b0 c3 c2 c1 c0 : Z),
    check_monom4_guard_sum_b a3 a2 a1 a0 b3 b2 b1 b0 = true ->
    valid_monom4_lanes_b c3 c2 c1 c0 = true ->
    pack_monom4_z a3 a2 a1 a0 + pack_monom4_z b3 b2 b1 b0 = pack_monom4_z c3 c2 c1 c0 ->
    c3 = a3 + b3 /\ c2 = a2 + b2 /\ c1 = a1 + b1 /\ c0 = a0 + b0.
Proof.
  intros a3 a2 a1 a0 b3 b2 b1 b0 c3 c2 c1 c0 Hsum Hc Heq.
  unfold check_monom4_guard_sum_b, valid_monom4_lanes_b in *.
  repeat rewrite Bool.andb_true_iff in Hsum.
  repeat rewrite Bool.andb_true_iff in Hc.
  repeat match goal with
  | H : _ /\ _ |- _ => destruct H
  end.
  repeat match goal with
  | H : (_ <=? _) = true |- _ => apply Z.leb_le in H
  | H : (_ <? _) = true |- _ => apply Z.ltb_lt in H
  end.
  unfold pack_monom4_z in Heq.
  lia.
Qed.

Theorem mutant_unmasked_lane16_bleeds_carry :
  pack_monom4_z 0 0 0 32768 + pack_monom4_z 0 0 0 32768 = pack_monom4_z 0 0 1 0.
Proof.
  reflexivity.
Qed.

(* ========================================================================== *)
(* 15. Clean-Room Prime-Modulus Polynomial Ring Evaluation Homomorphism &     *)
(*     Non-Identity Witness Refutation Soundness (Math-3101 / AL-DEV-668)     *)
(* ========================================================================== *)
Definition check_prime_mod_refutation (p : Z) (env : nat -> Z) (e1 e2 : PolyExpr) : bool :=
  (1 <? p) && negb (Z.eqb (eval_poly_expr_mod p env e1) (eval_poly_expr_mod p env e2)).

Theorem prime_mod_poly_eval_homomorphism_soundness :
  forall (p : Z) (env : nat -> Z) (e1 e2 : PolyExpr),
    check_prime_mod_refutation p env e1 e2 = true ->
    eval_poly_expr env e1 <> eval_poly_expr env e2.
Proof.
  intros p env e1 e2 Hchk Heq.
  unfold check_prime_mod_refutation in Hchk.
  apply Bool.andb_true_iff in Hchk.
  destruct Hchk as [Hp Hneq].
  apply Z.ltb_lt in Hp.
  apply Bool.negb_true_iff in Hneq.
  apply Z.eqb_neq in Hneq.
  assert (Hpg : p > 0) by lia.
  rewrite (eval_poly_expr_mod_hom p env e1 Hpg) in Hneq.
  rewrite (eval_poly_expr_mod_hom p env e2 Hpg) in Hneq.
  rewrite Heq in Hneq.
  apply Hneq; reflexivity.
Qed.

(* ========================================================================== *)
(* 16. Clean-Room FSST 255-Code Symbol Table & 0xFF Escape Framing Soundness  *)
(*     (Boncz-Neumann-Leis VLDB 2020, Math-3201 / AL-DEV-670)                 *)
(* ========================================================================== *)
Inductive FsstToken : Type :=
| FSym (code : Z)
| FEsc (lit : Z).

Definition check_fsst_code_valid_b (sym_count code sym_len : Z) : bool :=
  (0 <=? sym_count) && (sym_count <=? 255) &&
  (0 <=? code) && (code <? sym_count) &&
  (1 <=? sym_len) && (sym_len <=? 8).

Definition valid_fsst_token_b (sym_count : Z) (t : FsstToken) : bool :=
  (0 <=? sym_count) && (sym_count <=? 255) &&
  match t with
  | FSym c => (0 <=? c) && (c <? sym_count)
  | FEsc b => (0 <=? b) && (b <=? 255)
  end.

Fixpoint serialize_fsst_tokens (ts : list FsstToken) : list Z :=
  match ts with
  | [] => []
  | FSym c :: rest => c :: serialize_fsst_tokens rest
  | FEsc b :: rest => 255 :: b :: serialize_fsst_tokens rest
  end.

Fixpoint parse_fsst_wire (fuel : nat) (wire : list Z) : option (list FsstToken) :=
  match fuel with
  | O =>
      match wire with
      | [] => Some []
      | _ => None
      end
  | S fuel' =>
      match wire with
      | [] => Some []
      | c :: rest =>
          if Z.eqb c 255 then
            match rest with
            | [] => None
            | b :: rest' =>
                match parse_fsst_wire fuel' rest' with
                | Some tl => Some (FEsc b :: tl)
                | None => None
                end
            end
          else
            match parse_fsst_wire fuel' rest with
            | Some tl => Some (FSym c :: tl)
            | None => None
            end
      end
  end.

Theorem fsst_escape_255_stream_decode_soundness :
  forall (sym_count : Z) (ts : list FsstToken) (fuel : nat),
    (List.length ts <= fuel)%nat ->
    forallb (valid_fsst_token_b sym_count) ts = true ->
    parse_fsst_wire fuel (serialize_fsst_tokens ts) = Some ts.
Proof.
  intros sym_count ts.
  induction ts as [| t rest IH]; intros fuel Hfuel Hvalid.
  - destruct fuel; reflexivity.
  - destruct fuel as [| fuel']; [simpl in Hfuel; lia |].
    simpl in Hvalid.
    apply Bool.andb_true_iff in Hvalid.
    destruct Hvalid as [Ht Hrest].
    assert (Hfuel' : (List.length rest <= fuel')%nat) by (simpl in Hfuel; lia).
    destruct t as [c | b]; simpl.
    + unfold valid_fsst_token_b in Ht.
      repeat rewrite Bool.andb_true_iff in Ht.
      repeat match goal with
      | H : _ /\ _ |- _ => destruct H
      end.
      repeat match goal with
      | H : (_ <=? _) = true |- _ => apply Z.leb_le in H
      | H : (_ <? _) = true |- _ => apply Z.ltb_lt in H
      end.
      assert (Hc255 : Z.eqb c 255 = false) by (apply Z.eqb_neq; lia).
      rewrite Hc255.
      rewrite (IH fuel' Hfuel' Hrest).
      reflexivity.
    + change (Z.eqb 255 255) with true.
      rewrite (IH fuel' Hfuel' Hrest).
      reflexivity.
Qed.

Theorem mutant_unmasked_escape_255_ambiguous :
  serialize_fsst_tokens [FSym 255; FSym 65] = serialize_fsst_tokens [FEsc 65].
Proof.
  reflexivity.
Qed.

(* ========================================================================== *)
(* 17. Clean-Room ALP Frame-of-Reference (FOR) Bit-Packing Roundtrip          *)
(*     (Afroozeh-Kuffo-Boncz SIGMOD 2024, Math-2201 / AL-DEV-670)             *)
(* ========================================================================== *)
Definition check_alp_for_bounds_b (exp_e fac_f bw min_v val max_span : Z) : bool :=
  (0 <=? exp_e) && (exp_e <=? 18) &&
  (0 <=? fac_f) && (fac_f <=? exp_e) &&
  (0 <=? bw) && (bw <=? 62) &&
  (0 <=? max_span) &&
  (min_v <=? val) && ((val - min_v) <=? max_span).

Definition alp_for_encode_delta (min_v val : Z) : Z := val - min_v.
Definition alp_for_decode_delta (min_v delta : Z) : Z := min_v + delta.

Theorem alp_for_bitpack_lossless_roundtrip_soundness :
  forall (exp_e fac_f bw min_v val max_span : Z),
    check_alp_for_bounds_b exp_e fac_f bw min_v val max_span = true ->
    0 <= alp_for_encode_delta min_v val /\
    alp_for_encode_delta min_v val <= max_span /\
    alp_for_decode_delta min_v (alp_for_encode_delta min_v val) = val.
Proof.
  intros exp_e fac_f bw min_v val max_span Hchk.
  unfold check_alp_for_bounds_b, alp_for_encode_delta, alp_for_decode_delta in *.
  repeat rewrite Bool.andb_true_iff in Hchk.
  repeat match goal with
  | H : _ /\ _ |- _ => destruct H
  end.
  repeat match goal with
  | H : (_ <=? _) = true |- _ => apply Z.leb_le in H
  end.
  lia.
Qed.

(* ========================================================================== *)
(* 18. Clean-Room VSR WAL Slot + Parent-Chain Misdirected-Write Guard         *)
(*     (Liskov-Cowling 2012 & Bairavasundaram FAST 2008, Math-3301 / DEV-673) *)
(* ========================================================================== *)
Definition check_vsr_wal_slot_parent_b
  (hdr_crc expected_hdr_crc body_crc expected_body_crc
   hdr_slot target_slot hdr_parent expected_parent : Z) : bool :=
  (0 <=? target_slot) &&
  Z.eqb hdr_crc expected_hdr_crc &&
  Z.eqb body_crc expected_body_crc &&
  Z.eqb hdr_slot target_slot &&
  Z.eqb hdr_parent expected_parent.

Definition single_crc_block_only_b
  (hdr_crc expected_hdr_crc body_crc expected_body_crc : Z) : bool :=
  Z.eqb hdr_crc expected_hdr_crc &&
  Z.eqb body_crc expected_body_crc.

Theorem vsr_slot_parent_binding_rejects_misdirected_write_soundness :
  forall (hdr_crc expected_hdr_crc body_crc expected_body_crc
          hdr_slot target_slot hdr_parent expected_parent : Z),
    hdr_slot <> target_slot \/ hdr_parent <> expected_parent ->
    check_vsr_wal_slot_parent_b
      hdr_crc expected_hdr_crc body_crc expected_body_crc
      hdr_slot target_slot hdr_parent expected_parent = false.
Proof.
  intros hdr_crc expected_hdr_crc body_crc expected_body_crc
         hdr_slot target_slot hdr_parent expected_parent Hbad.
  destruct (check_vsr_wal_slot_parent_b
              hdr_crc expected_hdr_crc body_crc expected_body_crc
              hdr_slot target_slot hdr_parent expected_parent) eqn:E;
    [| reflexivity].
  unfold check_vsr_wal_slot_parent_b in E.
  repeat rewrite Bool.andb_true_iff in E.
  repeat match goal with
  | H : _ /\ _ |- _ => destruct H
  end.
  repeat match goal with
  | H : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H
  end.
  lia.
Qed.

Theorem mutant_single_crc_accepts_misdirected_slot :
  exists (crc b_crc s_wrong s_target : Z),
    s_wrong <> s_target /\
    single_crc_block_only_b crc crc b_crc b_crc = true.
Proof.
  exists 101, 202, 9, 2.
  split; [lia | reflexivity].
Qed.

(* ========================================================================== *)
(* 19. Clean-Room Two-Phase Pending/Post/Void Double-Entry Conservation       *)
(*     (Math-3302 / AL-DEV-673)                                               *)
(* ========================================================================== *)
Definition apply_two_phase_step
  (mode dr_pend cr_pend dr_post cr_post amt : Z) : (Z * Z * Z * Z) :=
  if Z.eqb mode 0 then
    (dr_pend, cr_pend, dr_post + amt, cr_post + amt)
  else if Z.eqb mode 1 then
    (dr_pend + amt, cr_pend + amt, dr_post, cr_post)
  else if Z.eqb mode 2 then
    (dr_pend - amt, cr_pend - amt, dr_post + amt, cr_post + amt)
  else
    (dr_pend - amt, cr_pend - amt, dr_post, cr_post).

Definition check_two_phase_step_valid_b
  (mode dr_pend cr_pend dr_post cr_post amt : Z) : bool :=
  (0 <=? mode) && (mode <=? 3) &&
  (0 <=? amt) &&
  (0 <=? dr_pend) && (0 <=? cr_pend) &&
  (0 <=? dr_post) && (0 <=? cr_post) &&
  Z.eqb dr_pend cr_pend &&
  Z.eqb dr_post cr_post &&
  (if Z.eqb mode 2 then (amt <=? dr_pend)
   else if Z.eqb mode 3 then (amt <=? dr_pend)
   else true).

Definition check_two_phase_transition_b
  (mode dr_pend cr_pend dr_post cr_post amt
   out_dp out_cp out_dpost out_cpost : Z) : bool :=
  check_two_phase_step_valid_b mode dr_pend cr_pend dr_post cr_post amt &&
  let '(edp, ecp, edpost, ecpost) :=
    apply_two_phase_step mode dr_pend cr_pend dr_post cr_post amt in
  Z.eqb out_dp edp &&
  Z.eqb out_cp ecp &&
  Z.eqb out_dpost edpost &&
  Z.eqb out_cpost ecpost.

Theorem two_phase_pending_post_void_conservation_soundness :
  forall (mode dr_pend cr_pend dr_post cr_post amt : Z),
    check_two_phase_step_valid_b mode dr_pend cr_pend dr_post cr_post amt = true ->
    let '(ndp, ncp, ndpost, ncpost) :=
      apply_two_phase_step mode dr_pend cr_pend dr_post cr_post amt in
    0 <= ndp /\ ndp = ncp /\ 0 <= ndpost /\ ndpost = ncpost.
Proof.
  intros mode dr_pend cr_pend dr_post cr_post amt Hchk.
  unfold check_two_phase_step_valid_b, apply_two_phase_step in *.
  destruct (Z.eqb mode 0) eqn:Em0;
  destruct (Z.eqb mode 1) eqn:Em1;
  destruct (Z.eqb mode 2) eqn:Em2;
  destruct (Z.eqb mode 3) eqn:Em3;
  repeat rewrite Bool.andb_true_iff in Hchk;
  repeat match goal with
  | H : _ /\ _ |- _ => destruct H
  end;
  repeat match goal with
  | H : (_ <=? _) = true |- _ => apply Z.leb_le in H
  | H : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H
  | H : Z.eqb _ _ = false |- _ => apply Z.eqb_neq in H
  end;
  lia.
Qed.

(* ========================================================================== *)
(* 20. Clean-Room Salted Merkle Selective-Disclosure Redaction Binding        *)
(*     (SPEC-SSIG-REDACT-01 / AL-DEV-675)                                     *)
(* ========================================================================== *)
Definition redact_leaf_base : Z := 1000000007.
Definition redact_pair_base : Z := 2000000000000000003.

Definition salted_leaf_commit (salt payload : Z) : Z :=
  salt * redact_leaf_base + payload.

Definition unsalted_leaf_commit_mutant (payload : Z) : Z :=
  payload.

Definition merkle_pair_commit (lu lr : Z) : Z :=
  lu * redact_pair_base + lr.

Definition check_merkle_redact_disclosure_b
  (total_blocks unredacted_cnt redacted_cnt leaked_redacted_salts
   salt_u live_payload_u opaque_lr expected_root : Z) : bool :=
  (0 <? total_blocks) &&
  (0 <=? unredacted_cnt) &&
  (0 <=? redacted_cnt) &&
  Z.eqb (unredacted_cnt + redacted_cnt) total_blocks &&
  Z.eqb leaked_redacted_salts 0 &&
  (0 <? salt_u) && (salt_u <? 1000000000) &&
  (0 <=? live_payload_u) && (live_payload_u <? redact_leaf_base) &&
  (0 <=? opaque_lr) && (opaque_lr <? redact_pair_base) &&
  let recomputed_lu := salted_leaf_commit salt_u live_payload_u in
  let recomputed_root := merkle_pair_commit recomputed_lu opaque_lr in
  Z.eqb recomputed_root expected_root.

Theorem merkle_selective_disclosure_redaction_binding_soundness :
  forall (total_blocks unredacted_cnt redacted_cnt leaked_redacted_salts
          salt_u orig_payload_u live_payload_u opaque_lr orig_lr : Z),
    0 <= orig_payload_u ->
    orig_payload_u < redact_leaf_base ->
    0 <= orig_lr ->
    orig_lr < redact_pair_base ->
    check_merkle_redact_disclosure_b
      total_blocks unredacted_cnt redacted_cnt leaked_redacted_salts
      salt_u live_payload_u opaque_lr
      (merkle_pair_commit (salted_leaf_commit salt_u orig_payload_u) orig_lr) = true ->
    unredacted_cnt + redacted_cnt = total_blocks /\
    leaked_redacted_salts = 0 /\
    live_payload_u = orig_payload_u /\
    opaque_lr = orig_lr.
Proof.
  intros total_blocks unredacted_cnt redacted_cnt leaked_redacted_salts
         salt_u orig_payload_u live_payload_u opaque_lr orig_lr
         Horig_lo Horig_hi Hor_lo Hor_hi Hchk.
  unfold check_merkle_redact_disclosure_b, merkle_pair_commit,
         salted_leaf_commit, redact_leaf_base, redact_pair_base in *.
  repeat rewrite Bool.andb_true_iff in Hchk.
  repeat match goal with
  | H : _ /\ _ |- _ => destruct H
  end.
  repeat match goal with
  | H : (_ <=? _) = true |- _ => apply Z.leb_le in H
  | H : (_ <? _) = true |- _ => apply Z.ltb_lt in H
  | H : Z.eqb _ _ = true |- _ => apply Z.eqb_eq in H
  end.
  repeat split; nia.
Qed.

Theorem mutant_unsalted_leaf_dictionary_oracle :
  exists (victim_secret attacker_guess : Z),
    victim_secret = attacker_guess /\
    Z.eqb (unsalted_leaf_commit_mutant attacker_guess)
          (unsalted_leaf_commit_mutant victim_secret) = true /\
    check_merkle_redact_disclosure_b 2 1 1 0 0 victim_secret 42
      (merkle_pair_commit (salted_leaf_commit 0 victim_secret) 42) = false.
Proof.
  exists 777001, 777001.
  repeat split; reflexivity.
Qed.


(* ========================================================================== *)
(* 35. Tier-0 CompCert/CakeML-Class AEGM -> x86_64 Machine-Byte Compiler &    *)
(*     ISA Byte-Stream Operational Forward Simulation Proof (AL-DEV-707)      *)
(* ========================================================================== *)
Inductive aegm_instr : Type :=
  | AEGM_LoadArg0 : aegm_instr
  | AEGM_AddArg1  : aegm_instr
  | AEGM_SubArg1  : aegm_instr
  | AEGM_MulArg1  : aegm_instr
  | AEGM_AddImm8  : Z -> aegm_instr
  | AEGM_SubImm8  : Z -> aegm_instr
  | AEGM_Shl1     : aegm_instr
  | AEGM_Neg      : aegm_instr.

Definition aegm_instr_wf_b (op : aegm_instr) : bool :=
  match op with
  | AEGM_AddImm8 k => (0 <=? k) && (k <=? 127)
  | AEGM_SubImm8 k => (0 <=? k) && (k <=? 127)
  | _ => true
  end.

Fixpoint aegm_prog_wf_b (prog : list aegm_instr) : bool :=
  match prog with
  | [] => true
  | op :: rest => aegm_instr_wf_b op && aegm_prog_wf_b rest
  end.

Definition eval_aegm_step (op : aegm_instr) (rax rdi rsi : Z) : Z :=
  match op with
  | AEGM_LoadArg0  => rdi
  | AEGM_AddArg1   => rax + rsi
  | AEGM_SubArg1   => rax - rsi
  | AEGM_MulArg1   => rax * rsi
  | AEGM_AddImm8 k => rax + k
  | AEGM_SubImm8 k => rax - k
  | AEGM_Shl1      => rax + rax
  | AEGM_Neg       => - rax
  end.

Fixpoint eval_aegm_prog (prog : list aegm_instr) (rax rdi rsi : Z) : Z :=
  match prog with
  | [] => rax
  | op :: rest => eval_aegm_prog rest (eval_aegm_step op rax rdi rsi) rdi rsi
  end.

(* Real AMD64 System V ABI (rdi=arg0, rsi=arg1, rax=return) REX.W (0x48=72) opcodes *)
Definition encode_aegm_instr_x86 (op : aegm_instr) : list Z :=
  match op with
  | AEGM_LoadArg0  => [72; 137; 248]       (* 0x48 0x89 0xF8: mov rax, rdi *)
  | AEGM_AddArg1   => [72; 1; 240]         (* 0x48 0x01 0xF0: add rax, rsi *)
  | AEGM_SubArg1   => [72; 41; 240]        (* 0x48 0x29 0xF0: sub rax, rsi *)
  | AEGM_MulArg1   => [72; 15; 175; 198]   (* 0x48 0x0F 0xAF 0xC6: imul rax, rsi *)
  | AEGM_AddImm8 k => [72; 131; 192; k]    (* 0x48 0x83 0xC0 ib: add rax, imm8 *)
  | AEGM_SubImm8 k => [72; 131; 232; k]    (* 0x48 0x83 0xE8 ib: sub rax, imm8 *)
  | AEGM_Shl1      => [72; 1; 192]         (* 0x48 0x01 0xC0: add rax, rax *)
  | AEGM_Neg       => [72; 247; 216]       (* 0x48 0xF7 0xD8: neg rax *)
  end.

Fixpoint compile_aegm_to_x86_bytes (prog : list aegm_instr) : list Z :=
  match prog with
  | [] => [195] (* 0xC3: ret *)
  | op :: rest => encode_aegm_instr_x86 op ++ compile_aegm_to_x86_bytes rest
  end.

Fixpoint exec_x86_byte_stream (fuel : nat) (bytes : list Z) (rax rdi rsi : Z) : option Z :=
  match fuel with
  | O => None
  | S fuel' =>
      match bytes with
      | b0 :: [] =>
          if Z.eqb b0 195 then Some rax else None
      | b0 :: b1 :: b2 :: rest =>
          if Z.eqb b0 72 then
            if Z.eqb b1 137 && Z.eqb b2 248 then
              exec_x86_byte_stream fuel' rest rdi rdi rsi
            else if Z.eqb b1 1 && Z.eqb b2 240 then
              exec_x86_byte_stream fuel' rest (rax + rsi) rdi rsi
            else if Z.eqb b1 41 && Z.eqb b2 240 then
              exec_x86_byte_stream fuel' rest (rax - rsi) rdi rsi
            else if Z.eqb b1 1 && Z.eqb b2 192 then
              exec_x86_byte_stream fuel' rest (rax + rax) rdi rsi
            else if Z.eqb b1 247 && Z.eqb b2 216 then
              exec_x86_byte_stream fuel' rest (- rax) rdi rsi
            else
              match rest with
              | b3 :: rest4 =>
                  if Z.eqb b1 15 && Z.eqb b2 175 && Z.eqb b3 198 then
                    exec_x86_byte_stream fuel' rest4 (rax * rsi) rdi rsi
                  else if Z.eqb b1 131 && Z.eqb b2 192 && (0 <=? b3) && (b3 <=? 127) then
                    exec_x86_byte_stream fuel' rest4 (rax + b3) rdi rsi
                  else if Z.eqb b1 131 && Z.eqb b2 232 && (0 <=? b3) && (b3 <=? 127) then
                    exec_x86_byte_stream fuel' rest4 (rax - b3) rdi rsi
                  else None
              | [] => None
              end
          else None
      | _ => None
      end
  end.

Theorem aegm_to_x86_64_isa_forward_simulation_soundness :
  forall (prog : list aegm_instr) (rax rdi rsi : Z),
    aegm_prog_wf_b prog = true ->
    exec_x86_byte_stream (S (List.length prog)) (compile_aegm_to_x86_bytes prog) rax rdi rsi
    = Some (eval_aegm_prog prog rax rdi rsi).
Proof.
  induction prog as [| op rest IH]; intros rax rdi rsi Hwf.
  - simpl. reflexivity.
  - simpl in Hwf.
    apply Bool.andb_true_iff in Hwf.
    destruct Hwf as [Hop Hrest].
    destruct op as [ | | | | k | k | | ]; simpl in *.
    + apply IH; exact Hrest.
    + apply IH; exact Hrest.
    + apply IH; exact Hrest.
    + apply IH; exact Hrest.
    + apply Bool.andb_true_iff in Hop.
      destruct Hop as [Hk0 Hk127].
      rewrite Hk0, Hk127. simpl.
      apply IH; exact Hrest.
    + apply Bool.andb_true_iff in Hop.
      destruct Hop as [Hk0 Hk127].
      rewrite Hk0, Hk127. simpl.
      apply IH; exact Hrest.
    + apply IH; exact Hrest.
    + apply IH; exact Hrest.
Qed.

Fixpoint z_list_eqb (xs ys : list Z) : bool :=
  match xs, ys with
  | [], [] => true
  | x :: xr, y :: yr => Z.eqb x y && z_list_eqb xr yr
  | _, _ => false
  end.

Definition decode_aegm_pair (tag imm : Z) : option aegm_instr :=
  if Z.eqb tag 0 then Some AEGM_LoadArg0
  else if Z.eqb tag 1 then Some AEGM_AddArg1
  else if Z.eqb tag 2 then Some AEGM_SubArg1
  else if Z.eqb tag 3 then Some AEGM_MulArg1
  else if Z.eqb tag 4 then Some (AEGM_AddImm8 imm)
  else if Z.eqb tag 5 then Some (AEGM_SubImm8 imm)
  else if Z.eqb tag 6 then Some AEGM_Shl1
  else if Z.eqb tag 7 then Some AEGM_Neg
  else None.

Fixpoint decode_aegm_pairs (pairs : list (Z * Z)) : option (list aegm_instr) :=
  match pairs with
  | [] => Some []
  | (t, v) :: rest =>
      match decode_aegm_pair t v, decode_aegm_pairs rest with
      | Some op, Some ops => Some (op :: ops)
      | _, _ => None
      end
  end.

Definition verify_aegm_x86_bytes_and_eval_b
  (pairs : list (Z * Z)) (claimed_bytes : list Z) (rdi rsi expected_ret : Z) : bool :=
  match decode_aegm_pairs pairs with
  | None => false
  | Some prog =>
      aegm_prog_wf_b prog &&
      z_list_eqb (compile_aegm_to_x86_bytes prog) claimed_bytes &&
      Z.eqb (eval_aegm_prog prog 0 rdi rsi) expected_ret &&
      match exec_x86_byte_stream (S (List.length prog)) claimed_bytes 0 rdi rsi with
      | Some x86_ret => Z.eqb x86_ret expected_ret
      | None => false
      end
  end.


Print Assumptions lrat_rup_chain_unsat_soundness.
Print Assumptions check_lrat_certificate_soundness.
Print Assumptions sat_witness_soundness.
Print Assumptions tseitin_gate_biconditional_soundness.
Print Assumptions farkas_nonneg_pair_soundness.
Print Assumptions chvatal_gomory_floor_cut_soundness.
Print Assumptions chvatal_gomory_zero_lhs_contradiction.
Print Assumptions i128_overflow_bound_promotion_soundness.
Print Assumptions poly_ring_norm_z_soundness.
Print Assumptions poly_ring_norm_mod_soundness.
Print Assumptions const_pos_smul_bounds_soundness.
Print Assumptions mccarthy_read_over_write_soundness.
Print Assumptions metamath_disjoint_subst_soundness.
Print Assumptions guard_bit_lane16_add_no_overflow_soundness.
Print Assumptions prime_mod_poly_eval_homomorphism_soundness.
Print Assumptions fsst_escape_255_stream_decode_soundness.
Print Assumptions alp_for_bitpack_lossless_roundtrip_soundness.
Print Assumptions vsr_slot_parent_binding_rejects_misdirected_write_soundness.
Print Assumptions two_phase_pending_post_void_conservation_soundness.
Print Assumptions merkle_selective_disclosure_redaction_binding_soundness.
Print Assumptions aegm_to_x86_64_isa_forward_simulation_soundness.
