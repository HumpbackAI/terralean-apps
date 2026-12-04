# GitHub repository permissions with policy templates

The same GitHub model, where each permission on a repository is granted through a Cedar policy template linked once per user, team or organisation and repository; the owning organisation's permissions still come from its attributes.

Source: [cedar-policy/cedar-examples at `9928034`, `oopsla2024-benchmarks/benches/github-templates/cedar`](https://github.com/cedar-policy/cedar-examples/tree/99280344d5500be00940102033053cfdaee29a86/oopsla2024-benchmarks/benches/github-templates/cedar). Licence: Apache License 2.0 (Copyright Cedar Contributors). The upstream licence and NOTICE are in [`../upstream-licenses/cedar-examples/`](../upstream-licenses/cedar-examples/). The upstream files we
ported from are in [`upstream/`](upstream/), unchanged.

This folder is that policy set ported to a TerraLean app by our Cedar port, and checked
request by request against Cedar.

## What the app declares

[`CedarOopslaGithubTemplates.lean`](./CedarOopslaGithubTemplates.lean) declares:

- one `entity` record type holding every Cedar entity: its id, its type, and one field
  for each attribute the policies read (14 fields in all);
- 8 relation record types, one for each hierarchy or membership test the policies make. A record exists for a principal and resource when the test holds:
  - `atom0`: the principal is in the resource's owner's admins.
  - `atom1`: a link of template adminTemplate admits the principal and resource.
  - `atom2`: a link of template maintainTemplate admits the principal and resource.
  - `atom3`: the principal is in the resource's owner's readers.
  - `atom4`: the principal is in the resource's owner's writers.
  - `atom5`: a link of template readTemplate admits the principal and resource.
  - `atom6`: a link of template triageTemplate admits the principal and resource.
  - `atom7`: a link of template writeTemplate admits the principal and resource.
- 5 commands, one for each Cedar action. A command has no effects. Its one check
  holds exactly when Cedar would allow the request, and you ask it with `explain_command`,
  which decides without writing anything;
- a rationale: 35 named conditions, one for each `and` and `or` in each check, each
  with examples where it holds and where it does not. A condition that is a whole policy,
  the request-type test or the whole check says so ("the fourth policy in the Cedar source,
  a permit, applies", counting policies from one in source order); other conditions are
  described by their parts where that fits in one sentence, and generically otherwise.

The Cedar source is 48 lines of policy; the Lean file is 378 lines,
most of it the generated explanation.

## What it cannot express yet

- The kernel does not walk hierarchies or test set membership inside an expression.
  Whoever loads the data writes the relation records: our loader computes them from
  Cedar's `parents` and set attributes. Keeping them current when a hierarchy changes is
  the loader's job, and today it is not atomic with the change.
- Template links are data here. A link of a Cedar template becomes relation records, so granting access is writing records, not adding a policy.
- Cedar errors (a missing attribute, a wrong type) become explicit guards in each check, so
  a policy whose condition would raise an error does not apply, as in Cedar.
- The commands declare no roles: who may ask for a decision is not modelled.
- Sets and records as values, `like` patterns, ip addresses, the datetime and duration functions, and entity tags have no kernel form yet. This app's policies use none of them; other Cedar policy sets that do cannot be ported today.

## How it was tested

We ran the Cedar team's own OOPSLA 2024 benchmark harness with the kernel added as a fourth engine beside Cedar and OpenFGA. The harness drew 80 random hierarchies (20 each at 5, 10, 20 and 50 entities per type; the paper used 200 hierarchies at seven sizes) and 500 random requests for each, 40,000 requests in all. The kernel and Cedar **agreed on every request** (0 disagreements; Cedar allowed 5,769).

On one laptop, the kernel's median decision took about 7.5 ms, reading PostgreSQL. Cedar, evaluating in memory inside the caller's process, took microseconds, and OpenFGA's in-memory store took well under a millisecond. These are local numbers, not cloud ones.

The app we measured named the entity fields by position (`a0_p`, `a1_p`, …). This one
names them after the Cedar attributes and adds the explanation. The generator builds both
from the same port and checks that they are the same program apart from the field names;
the port's code did not change between the measured runs and this build.

## Checking it

`app_check` with `compile: true` and `app_symbol: CedarOopslaGithubTemplates.app` compiles it, proves it well
formed and explained, and reports it activatable. To install it, follow
[Try an app](../../../README.md#try-an-app) with this folder's `.lean` file as `source`,
`app_symbol` `CedarOopslaGithubTemplates.app` and `app` `oopsla_github_templates`.
