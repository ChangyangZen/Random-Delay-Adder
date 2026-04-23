module random_delay (
  input  logic            clk,

  input  logic            in_valid,
  input  logic [32-1:0]   a_i,
  input  logic [32-1:0]   b_i,

  output logic [32-1:0]   out,
  output logic in_ready,
  output logic [31:0] sum_q,
  output logic state,
  output logic [31:0] work_d,
  output logic [31:0] work_q
);
  // state / registers
  typedef enum logic [0:0] { IDLE = 1'b0, RUN = 1'b1 } state_e;
  state_e state_q, state_d;

  assign state = state_d;

  //logic [31:0] sum_q;   // REGISTERED sum (sampled when we accept input)
  //logic [31:0] work_q;  // current work (registered)
  //logic [31:0] work_d;  // next-work combinational

  // helpers
  logic [31:0] next_work;
  logic [31:0] lsb_onehot;

  // ready signal: only accept when IDLE
  //logic in_ready;
  assign in_ready = (state_q == IDLE);

  assign lsb_onehot = work_q & ~(work_q - 32'd1);
  assign next_work  = work_q & (work_q - 32'd1);

  // combinational next-state for state and work (no sum writes here)
  always_comb begin
    state_d = state_q;
    work_d  = work_q;

    case (state_q)
      IDLE: begin
        if (in_valid && in_ready) begin
          work_d = a_i + b_i;
          state_d = RUN;
        end
        else begin
          // hold
          state_d = IDLE;
          work_d = work_q;
        end
      end

      RUN: begin
        // clear one LSB each cycle
        work_d = next_work;
        if (next_work == 32'd0) begin
          // finished clearing: go back to IDLE
          state_d = IDLE;
        end
      end

      default: begin
        state_d = IDLE;
        work_d  = work_q;
      end
    endcase
  end

  // sequential: update registers + out
  always_ff @(posedge clk) begin
    // update state & work
    state_q <= state_d;
    work_q  <= work_d;

    // sample the sum when a new request is accepted (IDLE and in_valid)
    if (state_q == IDLE && in_valid && in_ready) begin
      sum_q <= a_i + b_i;
    end

    if (state_q == IDLE && state_d == RUN) begin
      sum_q <= a_i + b_i;
      out <= 32'd0;
    end
    else if (state_q == RUN && state_d == IDLE) begin
      out <= sum_q;            // finished run -> publish stored sum
    end
    else begin
      // keep previous value
      out <= 0;
    end
  end

endmodule

module tb_flopped_adder_clear_ones;

  logic clk;
  logic in_valid;
  logic [32-1:0] a_i, b_i;

  logic [32-1:0] out;
  logic [32-1:0] sum_q;
  logic [31:0] work_q;
  logic [31:0] work_d;

  random_delay dut (
    .clk(clk),
    .in_valid(in_valid), .a_i(a_i), .b_i(b_i),
    .out(out),
    .in_ready(in_ready),
    .sum_q(sum_q),
    .state(state),
    .work_q(work_q),
    .work_d(work_d)
  );

  // Clock
  initial clk = 0;
  always #5 clk = ~clk;

  // Simple reset
   initial begin
   wait (dut.in_ready); @(posedge clk);
    in_valid = 1;
  a_i = 0; b_i = 2;
  @(posedge clk); in_valid = 0;

  // Wait until DUT is ready
  wait (dut.in_ready); @(posedge clk);
  in_valid = 1; a_i = 4; b_i = 0;
  @(posedge clk); in_valid = 0;

  wait (dut.in_ready); @(posedge clk);
  in_valid = 1; a_i = 1; b_i = 39;
  repeat(1)@(posedge clk);
   in_valid = 0;

  wait (dut.in_ready);
  in_valid = 1; a_i = 1; b_i = 11;
  repeat (3) @(posedge clk);
  in_valid = 0;

  repeat (6) @(posedge clk);
    $finish();
  end

  always @(posedge clk) begin
    $display("@%0t: state=%d, input a=%d, b=%d, in_valid=%d, sum_q=%d , out=%0d(0x%h), work_q=%d, work_d=%d", $time, state, a_i, b_i, in_valid, sum_q, out, out, work_q, work_d);
  end

endmodule