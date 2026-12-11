{-# LANGUAGE LambdaCase, OverloadedStrings #-}
-- Build against rzk-0.11.4 at fbd8b267. Use the release parser, including
-- its own literate extraction and aliases. No type checking or evaluation.
module Main where

import Control.Monad (forM_)
import Data.Aeson (Value, object, encode, (.=))
import qualified Data.ByteString.Lazy.Char8 as B
import Data.Data (Data, cast, gmapQ)
import Data.Maybe (fromMaybe)
import qualified Data.Text as T
import qualified Data.Text.IO as T
import qualified Language.Rzk.Syntax as R
import System.Environment (getArgs)
import System.Exit (die)

hasHole :: Data a => a -> Bool
hasHole x = case cast x :: Maybe R.HoleIdent of
  Just _ -> True
  Nothing -> or (gmapQ hasHole x)

-- Postfix application tree. An empty list means outside the #557 language.
simple :: R.Term -> Maybe [String]
simple (R.Var _ n) = Just [R.printTree n]
simple (R.App _ f a) = do
  xs <- simple f
  ys <- simple a
  pure (xs ++ ys ++ [""])
simple _ = Nothing

ordinary :: R.Param -> Maybe [String]
ordinary (R.ParamPatternType _ ps _) = traverse name ps where
  name (R.PatternVar _ v) = Just (R.printTree v)
  name _ = Nothing
ordinary _ = Nothing

-- Mirrors Decl.hs bindEliminators and Decl/Data.hs computeRules at the pin.
generated :: String -> R.DataBody -> [String]
generated d body =
  let cs = case body of
        R.NoDataBody _ -> []
        R.SomeDataBody _ constructors _ -> constructors
      paths = [R.printTree c | R.Constructor _ c _ (R.SomeConstructorType _ R.TypeId{}) <- cs]
      modes = if null paths then ["","op-","b-"] else [""]
  in [R.printTree c | R.Constructor _ c _ _ <- cs] ++
     [k ++ "-" ++ md ++ d | md <- modes, k <- ["ind","rec"]] ++
     ["compute-" ++ k ++ "-" ++ d ++ "-" ++ c | c <- paths, k <- ["ind","rec"]]

event :: R.Command -> Value
event cmd =
  let (line,col) = fromMaybe (0,0) (R.hasPosition cmd)
      emit :: String -> [String] -> [String] -> [String] -> [String] -> [String] -> [String] -> Value
      emit tag names uses extra locals header term = object
        ["line" .= line, "column" .= col, "canonical" .= R.printTree cmd,
         "hole" .= hasHole cmd, "tag" .= tag, "names" .= names, "uses" .= uses,
         "generated" .= extra, "locals" .= locals, "header" .= header, "body" .= term]
      basic tag names = emit tag names [] [] [] [] []
      ids = map R.printTree
  in case cmd of
    R.CommandSection _ n -> basic "open" [R.printTree n]
    R.CommandSectionEnd _ n -> basic "close" [R.printTree n]
    R.CommandSetOption _ k v -> basic "set" [k,v]
    R.CommandUnsetOption _ k -> basic "unset" [k]
    R.CommandAssume _ ns _ -> basic "parameter" (ids ns)
    R.CommandDefine _ n (R.DeclUsedVars _ us) ps a t ->
      let def = emit "definition" [R.printTree n] (ids us) []
      in case (traverse ordinary ps, simple a, simple t) of
        (Just bs, Just x, Just y) -> def (reverse (concat bs)) x y
        _ -> def [] [] []
    R.CommandData _ n (R.DeclUsedVars _ us) _ _ b ->
      emit "data" [R.printTree n] (ids us) (generated (R.printTree n) b) [] [] []
    R.CommandPostulate _ n (R.DeclUsedVars _ us) _ _ ->
      emit "postulate" [R.printTree n] (ids us) [] [] [] []
    R.CommandCheck{} -> basic "diagnostic" []
    R.CommandCompute{} -> basic "diagnostic" []
    R.CommandComputeWHNF{} -> basic "diagnostic" []
    R.CommandComputeNF{} -> basic "diagnostic" []

main :: IO ()
main = getArgs >>= \paths -> forM_ paths $ \path -> do
  input <- T.readFile path
  case R.parseModule input of
    Left msg -> die (path ++ ": " ++ T.unpack msg)
    Right (R.Module _ (R.LanguageDecl _ (R.Rzk1 _)) commands) ->
      B.putStrLn $ encode $ object
        ["code" .= R.tryExtractMarkdownCodeBlocks "rzk" input, "events" .= map event commands]
