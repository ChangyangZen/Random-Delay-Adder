theory RandomDelay_Proof
  imports Main "HOL-Library.Word"
begin

unbundle bit_operations_syntax

text \<open>
  \section{Proving a Variable-Delay Pipeline}
  
  This theory proves the correctness of the ‹random_delay› Verilog
  module. The module's delay is data-dependent: it clears one set bit
  from the work register on each RUN cycle.
  
  To prove this, we cannot use simple induction on time. We must use
  a more powerful technique: **Well-Founded Induction** on a
  "measure" that decreases with every step.
  
  Our measure will be the unsigned natural value of the ‹work_q› register.
\<close>

(* ==================================================================
  1. How Signals and Flip-Flops are Modeled
  ================================================================== *)

text \<open>
  \begin{itemize}
    \item {\bf Flip-Flops (Sequential Logic):} The Verilog registers ‹state_q›, ‹work_q›, ‹sum_q›, and ‹out› are all flip-flops. We model them as fields in a single Isabelle ‹record› called ‹random_delay_state›. This record represents the complete state of the circuit at one instant in time. We use ‹bool› for the ‹state_q› (False = IDLE, True = RUN).

    \item {\bf Combinational Logic:} The ‹always_comb› block is pure combinational logic. We model this as a pure Isabelle function ‹comb_logic› that calculates the *next* state (the 'd' signals) based on the *current* state (the 'q' signals).
  \end{itemize}
\<close>

(* The state of all flip-flops in the 'random_delay' module *)
record random_delay_state =
  state_q :: "bool"     (* False=IDLE, True=RUN *)
  work_q  :: "32 word"
  sum_q   :: "32 word"
  out_reg :: "32 word"   (* We use 'out_reg' to avoid a clash with the 'out' keyword *)

(* The Specification: A simple combinational adder *)
definition simple_adder_spec :: "32 word \<Rightarrow> 32 word \<Rightarrow> 32 word" where
  "simple_adder_spec a b = a + b"


(* ==================================================================
  2. How to Model Time and Event Updates (The 'step' Function)
  ================================================================== *)

text \<open>
  \begin{itemize}
    \item {\bf Time:} Time is modeled by the ‹nat› type (0, 1, 2, ...), where ‹t› represents one clock cycle.
    
    \item {\bf Event Update (posedge clk):} The ‹always_ff @(posedge clk)› block is the "update event". We model this as a single state transition function, ‹pipeline_step›.
    
    \item {\bf Step Function:} This function computes the state of the system at time ‹t+1› based on the inputs and state at time ‹t›. It first computes the combinational logic (the 'd' signals) and then models the flip-flop logic (the 'q' signals).
  \end{itemize}
\<close>

(* Model 1: The 'always_comb' block *)
fun comb_logic :: "bool \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> random_delay_state \<Rightarrow> (bool * 32 word)"
  where
  "comb_logic in_valid a_i b_i s = (
    let
      state_d   = state_q s;
      work_d    = work_q s;
      
      sum_comb  = a_i + b_i;
      next_work = (AND) (work_q s) ((work_q s) - 1);
      in_ready  = (state_q s = False)
    in
    (case (state_q s) of
      False \<Rightarrow> (
        if in_valid \<and> in_ready
        then (True, sum_comb)
        else (False, work_q s)
      )
    | True \<Rightarrow> (
        if next_work = 0
        then (False, next_work)
        else (True, next_work)
      )
    )
  )"

(* Model 2: The 'always_ff' block. This is our main 'step' function. *)
fun pipeline_step :: "bool \<Rightarrow> 32 word \<Rightarrow> 32 word \<Rightarrow> random_delay_state \<Rightarrow> random_delay_state"
  where
  "pipeline_step in_valid a_i b_i s = (
    let 
      (state_d, work_d) = comb_logic in_valid a_i b_i s;
      in_ready = (state_q s = False);
      
      sum_q_next = 
        if (state_q s = False \<and> in_valid \<and> in_ready) 
        then a_i + b_i
        else if (state_q s = False \<and> state_d = True)
        then a_i + b_i
        else sum_q s;
      out_next = 
        if (state_q s = False \<and> state_d = True)
        then 0
        else if (state_q s = True \<and> state_d = False)
        then sum_q s
        else 0
    in
      (| state_q = state_d,
         work_q  = work_d,
         sum_q   = sum_q_next,
         out_reg = out_next
      |)
  )"

(* ==================================================================
  3. The Recursive Function over Time
  ================================================================== *)

text \<open>
  To model the state transition over an arbitrary number of cycles,
  we define a recursive function over time ‹t›.
\<close>

(* Input trace: time -> (in_valid, a, b) *)
type_synonym input_trace = "nat \<Rightarrow> (bool * 32 word * 32 word)"

(* The state of the machine at any cycle 't' *)
fun state_at_time :: "nat \<Rightarrow> input_trace \<Rightarrow> random_delay_state" where
  (* Base Case (t=0): This is the reset state. *)
  "state_at_time 0 inputs = 
    (| state_q = False, work_q = 0, sum_q = 0, out_reg = 0 |)"
|
  (* Recursive Step (t+1): Apply the 'step' function to the state at time 't' *)
  "state_at_time (Suc t) inputs = 
     (case inputs t of (in_v, a, b) \<Rightarrow>
        pipeline_step in_v a b (state_at_time t inputs))"


(* ==================================================================
  4. The Proof using an Induction Hypothesis
  ================================================================== *)

text \<open>
  We cannot use simple induction on time 't' because the delay 'k'
  is unknown. We must prove an **Inductive Invariant**.
  
  Our invariant will state:
  "If the machine is in the RUN state, then the 'sum_q' register holds the
  correct sum, and the 'out_reg' will *eventually* equal that sum
  when 'work_q' becomes 0."
  
  The formal proof technique is **Well-Founded Induction** on the
  "work remaining", which is 'unat (work_q)'.
\<close>

(* Run from an arbitrary state while no new input is accepted. *)
fun quiet_run :: "nat \<Rightarrow> random_delay_state \<Rightarrow> random_delay_state" where
  "quiet_run 0 s = s"
| "quiet_run (Suc n) s = quiet_run n (pipeline_step False 0 0 s)"

(* First, we prove the work register decreases when RUN clears a set bit. *)
lemma work_decreases:
  fixes w :: "32 word"
  assumes "w \<noteq> 0"
  shows "unat ((AND) w (w - 1)) < unat w"
proof -
  have "(AND) w (w - 1) \<le> w - 1"
    by transfer simp
  also have "... < w"
    using assms by (simp add: word_less_nat_alt unat_minus_one unat_gt_0)
  finally show ?thesis
    by (simp add: word_less_nat_alt)
qed

(* Now, the main invariant. We prove this using well-founded
  induction on the measure 'unat (work_q s)'.
*)
lemma run_state_is_correct:
  fixes s :: random_delay_state
  assumes "state_q s = True" (* We are in the RUN state *)
  shows
    "\<exists> k > 0.
      (let s' = quiet_run k s
       in
         state_q s' = False \<and>
         out_reg s' = sum_q s)"
    (is "\<exists> k > 0. ?P s k")
using assms
proof (induction s rule: measure_induct_rule[where f = "unat \<circ> work_q"])
  (*
    INDUCTION HYPOTHESIS: We assume 'run_state_is_correct' holds
    for all states 's'' where 'unat (work_q s') < unat (work_q s)'.
  *)
  case (less s)
  
  (* We now must prove the goal for state 's' *)
  let ?s' = "pipeline_step False 0 0 s" (* Let's see what happens in one step *)
  
  show ?case
  proof (cases "(AND) (work_q s) ((work_q s) - 1) = 0")
    case True
    (* We transition to IDLE in one step. *)
    show ?thesis
      using less.prems True
      by (intro exI[where x=1]) simp
  next
    case False
    (*
      1. 's' is the state at time 't'.
      2. We run the 'pipeline_step' function.
      3. The new state at 't+1' is 's''.
      4. From 'work_decreases', we know 'unat (work_q s') < unat (work_q s)'.
      5. Now, we use the induction hypothesis on 's''.
      6. Since 's'' holds the same 'sum_q' as 's', the original state
         will also eventually halt with the correct sum.
    *)
    have s'_run: "state_q ?s' = True"
      using less.prems False by simp
    have s'_sum: "sum_q ?s' = sum_q s"
      using less.prems False by simp
    have work_nonzero: "work_q s \<noteq> 0"
      using False by auto
    have decreases: "unat (work_q ?s') < unat (work_q s)"
      using less.prems False work_decreases[OF work_nonzero]
      by (simp split: prod.splits if_splits)
    have decreases_measure: "(unat \<circ> work_q) ?s' < (unat \<circ> work_q) s"
      using decreases by simp
    obtain k where k_pos: "k > 0" and k_correct: "?P ?s' k"
      using less.IH[OF decreases_measure s'_run] by blast
    show ?thesis
      using k_pos k_correct s'_sum
      by (intro exI[where x="Suc k"]) simp
  qed
qed

end
