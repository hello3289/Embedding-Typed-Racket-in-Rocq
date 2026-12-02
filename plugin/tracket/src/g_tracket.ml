let _ = Mltop.add_known_module "tracket.plugin"

# 3 "src/g_tracket.mlg"
 
  open Stdarg

# 8 "src/g_tracket.ml"

let () = Vernacextend.static_vernac_extend ~plugin:(Some "tracket.plugin") ~command:"TRacket" ~classifier:(fun ~atts:_ _ -> Vernacextend.classify_as_sideeff) ?entry:None 
         [(Vernacextend.TyML
         (false,
          Vernacextend.TyTerminal
          ("TRacket",
           Vernacextend.TyNonTerminal (Extend.TUentry (Genarg.get_arg_tag wit_ident),
           Vernacextend.TyNonTerminal (Extend.TUentry (Genarg.get_arg_tag wit_open_binders),
           Vernacextend.TyTerminal
           (":",
            Vernacextend.TyNonTerminal (Extend.TUentry (Genarg.get_arg_tag wit_constr),
            Vernacextend.TyTerminal
            (":=",
             Vernacextend.TyNonTerminal (Extend.TUentry (Genarg.get_arg_tag wit_constr),
             Vernacextend.TyNil))))))),
          (let coqpp_body name inputs result_type body () =
            Vernactypes.vtdefault (fun () -> 
# 11 "src/g_tracket.mlg"
    Remake.run name inputs result_type body 
# 28 "src/g_tracket.ml"
) in
            fun name inputs result_type body ?loc ~atts () ->
            coqpp_body name inputs result_type body
              (Attributes.unsupported_attributes atts)),
          None))]

