# Tail-call verification

The `tail_call_unsafe_checkpoint` test checks constant, symbolic, and guarded
arguments at a `TailCall` checkpoint. It also checks a tail-call helper's return
value and write effect. An unresolved unsafe function-pointer call remains
`UNKNOWN`, whether it is a tail call or an ordinary call.
