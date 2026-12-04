# Retail agent tool permissions

The retail domain of τ²-Cedar, a research fork of Sierra's τ²-bench that puts Cedar in front of an AI customer-service agent's tool calls. Its policies say which tools the agent may call on which users and orders, and in which order states (for example, an order may be cancelled only while it is pending).

Source: [Rartemos/tau2-cedar at `7b3c4dc`, `cedar`](https://github.com/Rartemos/tau2-cedar/tree/7b3c4dc98a9062994c46d39a3035a1097ad6c109/cedar). Licence: MIT License (Copyright (c) 2025 Sierra Research). The upstream licence is in [`../upstream-licenses/tau2-cedar/`](../upstream-licenses/tau2-cedar/). The upstream files we
ported from are in [`upstream/`](upstream/), unchanged.

This folder is that policy set ported to a TerraLean app by our Cedar port, and checked
request by request against Cedar.

## What the app declares

[`CedarTau2Retail.lean`](./CedarTau2Retail.lean) declares:

- one `entity` record type holding every Cedar entity: its id, its type, and one field
  for each attribute the policies read (11 fields in all);
- no relation record types: these policies need no hierarchy walk;
- 26 commands, one for each Cedar action. A command has no effects. Its one check
  holds exactly when Cedar would allow the request, and you ask it with `explain_command`,
  which decides without writing anything;
- a rationale: 48 named conditions, one for each `and` and `or` in each check, each
  with examples where it holds and where it does not. A condition that is a whole policy,
  the request-type test or the whole check says so ("the fourth policy in the Cedar source,
  a permit, applies", counting policies from one in source order); other conditions are
  described by their parts where that fits in one sentence, and generically otherwise.

The Cedar source is 273 lines of policy; the Lean file is 682 lines,
most of it the generated explanation.

## What it cannot express yet

- The kernel does not walk hierarchies or test set membership inside an expression. These
  policies need neither, so this app has no relation records.
- Cedar errors (a missing attribute, a wrong type) become explicit guards in each check, so
  a policy whose condition would raise an error does not apply, as in Cedar.
- The commands declare no roles: who may ask for a decision is not modelled.
- Sets and records as values, `like` patterns, ip addresses, the datetime and duration functions, and entity tags have no kernel form yet. This app's policies use none of them; other Cedar policy sets that do cannot be ported today.

## How it was tested

We built a Cedar request from every expected tool call in τ²-Cedar's retail tasks (outside the tenth we developed against), plus a copy of each with the principal swapped: 1,000 requests over 198 distinct sets of entities. The kernel and Cedar **agreed on every request** (0 disagreements; Cedar allowed 496). The kernel's median decision took about 0.7 ms on one laptop, reading PostgreSQL.

The app we measured named the entity fields by position (`a0_p`, `a1_p`, …). This one
names them after the Cedar attributes and adds the explanation. The generator builds both
from the same port and checks that they are the same program apart from the field names;
the port's code did not change between the measured runs and this build.

## Checking it

`app_check` with `compile: true` and `app_symbol: CedarTau2Retail.app` compiles it, proves it well
formed and explained, and reports it activatable. To install it, follow
[Try an app](../../../README.md#try-an-app) with this folder's `.lean` file as `source`,
`app_symbol` `CedarTau2Retail.app` and `app` `tau2_retail`.
