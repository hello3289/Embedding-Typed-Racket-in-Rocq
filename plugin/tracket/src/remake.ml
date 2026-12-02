(*
 * I don't know how comments work but this is how they
 * formatted it in the tutorials lol
 *
 * I probably need a separate function that detects
 * if the body has an `if` because the inputs to 
 * if shouldn't be in a match
 * actually no I should just be able to ignore it in the syntax tree
 * I can already see pain in my future but I will ignore it
 *)

(*
 * inputs is a list, body will be an ast node
 *)

(*
 * this should return a list of TR input variables 
 * and their TR types 
 *)

open Constrexpr

let parse_inputs ~inputs = 
  List.filter_map
    (function 
      | CLocalAssum (names, _, Default Explicit, types) -> Some (names , types)
      | CLocalPattern _ -> None
      | CLocalDef (n, _, _, _) -> None
      | CLocalAssum (_, _, _, _) -> None)
    inputs

(* let make_body ~inputs ~body = 
  ...

let run ~name ~inputs ~result_type ~body = 
  ...
*)