"""Upstream comparison and verification of axiom reports for the main results."""
import argparse
import hashlib
from pathlib import Path
import re
import subprocess as sp

root = Path(__file__).resolve().parents[1]
formal = root / "formal"
rev = "7f9b65c76dcfa68df420cf2418345bcdad40c19d"
upstream = {
    "FormalConjecturesForMathlib/Combinatorics/Hypergraph/Finite.lean":
    "0823fba654c8fd849c821338e6624aefac6935a92836523dde9eb6524874949a",
    "FormalConjectures/ErdosProblems/719.lean":
    "7aa1bb617ff3de9f3a68e6f2e91e5055acd2eecced677628f341a342130f18d5",
}
reports = {
    "Sauer.Roots.Admissible.restrict",
    "Sauer.Roots.Best.direct",
    "Sauer.Roots.Best.expose",
    "Sauer.Roots.Best.extend_bi",
    "Sauer.Roots.Best.has_mark",
    "Sauer.Roots.Best.high_cycle",
    "Sauer.Roots.Best.literals",
    "Sauer.Roots.Best.only",
    "Sauer.Roots.Best.orders",
    "Sauer.Roots.Best.protects",
    "Sauer.Roots.Best.residual",
    "Sauer.Roots.Best.single",
    "Sauer.Roots.Best.swap",
    "Sauer.Roots.Best.tag",
    "Sauer.Roots.Best.unserved",
    "Sauer.Roots.Bi.sub",
    "Sauer.Roots.Block.alone",
    "Sauer.Roots.Block.closed",
    "Sauer.Roots.Block.degree",
    "Sauer.Roots.Block.erase_near",
    "Sauer.Roots.Block.leaves",
    "Sauer.Roots.Block.mate",
    "Sauer.Roots.Block.nonempty",
    "Sauer.Roots.Block.unique",
    "Sauer.Roots.Branches.avoid",
    "Sauer.Roots.Branches.flexible",
    "Sauer.Roots.Branches.group",
    "Sauer.Roots.Branches.left_paid",
    "Sauer.Roots.Branches.link",
    "Sauer.Roots.Branches.restrict",
    "Sauer.Roots.Branches.retain",
    "Sauer.Roots.Branches.right_cut",
    "Sauer.Roots.Branches.right_protected",
    "Sauer.Roots.Branches.row",
    "Sauer.Roots.Branches.sparse_controls",
    "Sauer.Roots.Branches.terminal",
    "Sauer.Roots.Branches.through",
    "Sauer.Roots.Closed.clear",
    "Sauer.Roots.Closed.pay",
    "Sauer.Roots.Closed.remaining",
    "Sauer.Roots.Closed.shrink",
    "Sauer.Roots.Colour.edge",
    "Sauer.Roots.Colour.exists_min",
    "Sauer.Roots.Colour.hall",
    "Sauer.Roots.Colour.mono_bound",
    "Sauer.Roots.Colour.spare_edge",
    "Sauer.Roots.Controls.first",
    "Sauer.Roots.Controls.second",
    "Sauer.Roots.Controls.sides",
    "Sauer.Roots.Controls.y_high",
    "Sauer.Roots.FewSchedule.toLinks",
    "Sauer.Roots.Forest.distinct",
    "Sauer.Roots.Forest.reduce",
    "Sauer.Roots.Frame.splice",
    "Sauer.Roots.Graph.bipartite",
    "Sauer.Roots.Graph.close_box",
    "Sauer.Roots.Graph.cut",
    "Sauer.Roots.Graph.discard",
    "Sauer.Roots.Graph.ends",
    "Sauer.Roots.Graph.find",
    "Sauer.Roots.Graph.flip",
    "Sauer.Roots.Graph.ground",
    "Sauer.Roots.Graph.live",
    "Sauer.Roots.Graph.recover",
    "Sauer.Roots.Graph.retain",
    "Sauer.Roots.Graph.scope",
    "Sauer.Roots.Graph.separated",
    "Sauer.Roots.Graph.sub",
    "Sauer.Roots.Graph.two_vertices",
    "Sauer.Roots.Groups.choose",
    "Sauer.Roots.Groups.exact_forest",
    "Sauer.Roots.Groups.plans",
    "Sauer.Roots.Groups.signed",
    "Sauer.Roots.Groups.size",
    "Sauer.Roots.Groups.small",
    "Sauer.Roots.Groups.sub",
    "Sauer.Roots.Groups.tickets",
    "Sauer.Roots.Heads.frame",
    "Sauer.Roots.Heads.inj",
    "Sauer.Roots.Heads.route",
    "Sauer.Roots.Layout.repeat_index",
    "Sauer.Roots.Layout.twice",
    "Sauer.Roots.LinkSchedule.cover",
    "Sauer.Roots.Live.zone",
    "Sauer.Roots.OddCycle.conflict",
    "Sauer.Roots.OddCycle.mono",
    "Sauer.Roots.OddCycle.through",
    "Sauer.Roots.OneSchedule.toLinks",
    "Sauer.Roots.Orders.fee_disjoint",
    "Sauer.Roots.Path.card",
    "Sauer.Roots.Path.colours",
    "Sauer.Roots.Path.first",
    "Sauer.Roots.Path.initial",
    "Sauer.Roots.Path.last",
    "Sauer.Roots.Path.left",
    "Sauer.Roots.Path.mono",
    "Sauer.Roots.Path.odd_distinct",
    "Sauer.Roots.Path.right",
    "Sauer.Roots.Path.through",
    "Sauer.Roots.Pays.mono",
    "Sauer.Roots.Pays.sub",
    "Sauer.Roots.Pivot.sub",
    "Sauer.Roots.Plan.enlarge",
    "Sauer.Roots.Plan.left",
    "Sauer.Roots.Plan.right",
    "Sauer.Roots.Protected.cut",
    "Sauer.Roots.Protected.drop",
    "Sauer.Roots.Ray.required",
    "Sauer.Roots.Ray.saved",
    "Sauer.Roots.Reached.extend",
    "Sauer.Roots.Routed.use",
    "Sauer.Roots.Scheme.pivot",
    "Sauer.Roots.Scheme.rays",
    "Sauer.Roots.Scheme.views",
    "Sauer.Roots.Scheme.witnesses",
    "Sauer.Roots.Selection.assign",
    "Sauer.Roots.Selection.distinct",
    "Sauer.Roots.Selection.inside",
    "Sauer.Roots.Selection.routing",
    "Sauer.Roots.Selection.size",
    "Sauer.Roots.Selection.twin_order",
    "Sauer.Roots.Selection.value",
    "Sauer.Roots.Sparse.consecutive",
    "Sauer.Roots.Sparse.sub",
    "Sauer.Roots.Sparse.zone_empty",
    "Sauer.Roots.SplitAll.plans",
    "Sauer.Roots.Strong.add_cost",
    "Sauer.Roots.Strong.mono",
    "Sauer.Roots.Strong.weak",
    "Sauer.Roots.Tag.unique",
    "Sauer.Roots.Through.mono",
    "Sauer.Roots.Ticket.coord",
    "Sauer.Roots.Ticket.free",
    "Sauer.Roots.Ticket.heavy",
    "Sauer.Roots.Ticket.light",
    "Sauer.Roots.Ticket.no_loop",
    "Sauer.Roots.Ticket.unique",
    "Sauer.Roots.Tight.fault",
    "Sauer.Roots.Tight.glue",
    "Sauer.Roots.Tight.outside",
    "Sauer.Roots.Tight.pivot",
    "Sauer.Roots.Tight.repeat_pos",
    "Sauer.Roots.Tight.size",
    "Sauer.Roots.Tight.solve",
    "Sauer.Roots.Together.eq_corridor",
    "Sauer.Roots.Together.refl",
    "Sauer.Roots.Together.symm",
    "Sauer.Roots.Together.trans",
    "Sauer.Roots.Twice.count",
    "Sauer.Roots.Twice.fuse",
    "Sauer.Roots.Twice.pick",
    "Sauer.Roots.Twice.spare",
    "Sauer.Roots.Twice.sub",
    "Sauer.Roots.Valid.add",
    "Sauer.Roots.Valid.independent",
    "Sauer.Roots.Valid.narrow",
    "Sauer.Roots.Valid.ready",
    "Sauer.Roots.Valid.sub",
    "Sauer.Roots.View.right_cut",
    "Sauer.Roots.View.right_protected",
    "Sauer.Roots.View.right_sparse",
    "Sauer.Roots.Weak.materialize",
    "Sauer.Roots.Weak.mono",
    "Sauer.Roots.Weak.pairs",
    "Sauer.Roots.add_singleton",
    "Sauer.Roots.adjacent",
    "Sauer.Roots.adjacent_branches",
    "Sauer.Roots.adjacent_protected",
    "Sauer.Roots.apart",
    "Sauer.Roots.best_marks",
    "Sauer.Roots.block_inside",
    "Sauer.Roots.branchesOnOdd_correct",
    "Sauer.Roots.clean_bound",
    "Sauer.Roots.clear_drop",
    "Sauer.Roots.colour_flip",
    "Sauer.Roots.corollary_three",
    "Sauer.Roots.corridor_groups",
    "Sauer.Roots.corridor_sub",
    "Sauer.Roots.cover_add",
    "Sauer.Roots.cross",
    "Sauer.Roots.cross_allowance",
    "Sauer.Roots.direction_swap",
    "Sauer.Roots.empty_weak",
    "Sauer.Roots.erdos_719_few_branches",
    "Sauer.Roots.erdos_719_of_paired_schedule",
    "Sauer.Roots.erdos_719_one_branch",
    "Sauer.Roots.exact_reinsert",
    "Sauer.Roots.exact_unfuse",
    "Sauer.Roots.exterior",
    "Sauer.Roots.extra_scheme",
    "Sauer.Roots.fee_sub",
    "Sauer.Roots.few_hereditary",
    "Sauer.Roots.few_wke",
    "Sauer.Roots.flip_ne",
    "Sauer.Roots.freed",
    "Sauer.Roots.konig",
    "Sauer.Roots.layout",
    "Sauer.Roots.left_of_charge",
    "Sauer.Roots.mem_blocks",
    "Sauer.Roots.mem_branchesOnOdd",
    "Sauer.Roots.mem_corridor",
    "Sauer.Roots.mem_corridors",
    "Sauer.Roots.mem_fee",
    "Sauer.Roots.mem_flex",
    "Sauer.Roots.mem_marks",
    "Sauer.Roots.mem_near",
    "Sauer.Roots.mem_peeled",
    "Sauer.Roots.mem_rows",
    "Sauer.Roots.mem_served",
    "Sauer.Roots.mem_spare",
    "Sauer.Roots.mem_tickets",
    "Sauer.Roots.near_mono",
    "Sauer.Roots.near_mono_graph",
    "Sauer.Roots.near_symm",
    "Sauer.Roots.necessary",
    "Sauer.Roots.negative",
    "Sauer.Roots.not_forest",
    "Sauer.Roots.obstruction",
    "Sauer.Roots.one_branch",
    "Sauer.Roots.one_cover",
    "Sauer.Roots.one_edge_clean",
    "Sauer.Roots.one_hereditary",
    "Sauer.Roots.oppose",
    "Sauer.Roots.opposite_twice",
    "Sauer.Roots.orientations",
    "Sauer.Roots.paid_cross",
    "Sauer.Roots.paired_roots",
    "Sauer.Roots.paper_one",
    "Sauer.Roots.paper_two",
    "Sauer.Roots.pay_cross",
    "Sauer.Roots.pay_last",
    "Sauer.Roots.payments",
    "Sauer.Roots.peel",
    "Sauer.Roots.pool_live",
    "Sauer.Roots.protected_bipartite",
    "Sauer.Roots.protected_matching",
    "Sauer.Roots.quarter",
    "Sauer.Roots.quota_live",
    "Sauer.Roots.quota_sub",
    "Sauer.Roots.reached_neighbour",
    "Sauer.Roots.refined",
    "Sauer.Roots.reinsert",
    "Sauer.Roots.remove",
    "Sauer.Roots.representatives",
    "Sauer.Roots.restore",
    "Sauer.Roots.restrict_cost",
    "Sauer.Roots.rows_disjoint",
    "Sauer.Roots.rows_scheme",
    "Sauer.Roots.rows_sub",
    "Sauer.Roots.select_roots",
    "Sauer.Roots.served_mono",
    "Sauer.Roots.shared",
    "Sauer.Roots.short_path",
    "Sauer.Roots.single_row",
    "Sauer.Roots.slot",
    "Sauer.Roots.slots_small",
    "Sauer.Roots.small_sparse",
    "Sauer.Roots.sparse_clean",
    "Sauer.Roots.sparse_erase_end",
    "Sauer.Roots.sparse_half",
    "Sauer.Roots.sparse_of_zone_empty",
    "Sauer.Roots.split_flip",
    "Sauer.Roots.theorem_one",
    "Sauer.Roots.theorem_two",
    "Sauer.Roots.theorem_two_refined",
    "Sauer.Roots.ticket",
    "Sauer.Roots.tickets_image",
    "Sauer.Roots.tickets_only",
    "Sauer.Roots.tickets_pair",
    "Sauer.Roots.tickets_single",
    "Sauer.Roots.tickets_size",
    "Sauer.Roots.twin",
    "Sauer.Roots.twist_eq",
    "Sauer.Roots.twist_opposite",
    "Sauer.Roots.two_only",
    "Sauer.Roots.unequal_reverse",
    "Sauer.Roots.unfuse",
    "Sauer.Roots.zone_cut",
    "Sauer.Roots.zone_drop",
    "Sauer.Roots.zone_mono",
    "Sauer.Roots.zone_sub",
    "Sauer.Roots.zone_twice",
}


def require(cond, msg):
    if not cond:
        raise ValueError(msg)


def extract(text, pat):
    m = re.search(pat, text, re.S)
    require(m, "Pattern missing: " + pat)
    return m[1]


def compare(directory):
    data = {}
    for path, digest in upstream.items():
        name = path.split("/")[-1]
        if directory is not None:
            raw = (directory/name).read_bytes()
        else:
            url = f"https://raw.githubusercontent.com/google-deepmind/formal-conjectures/{rev}/{path}"
            raw = sp.check_output(["curl", "-fsSL", "--retry", "4", "--max-time", "75", url])
        require(hashlib.sha256(raw).hexdigest() == digest, f"Unexpected upstream {name}")
        data[name] = raw.decode()
    local = (formal/"Statement.lean").read_text()
    for name in ("IsUniform", "ContainsCompleteHypergraph", "IsCompleteHypergraphDecomposition",
                 "extremalNumber", "cliqueExtremalNumber"):
        pattern = r"(?m)^((?:noncomputable )?def " + name + r" .*?)\n\n"
        require(extract(local, pattern) == extract(data["Finite.lean"], pattern), name)
    def statement(text, name):
        return " ".join(extract(text, r"theorem "+name+r" :(.*?) := by").split())
    stmt = statement(data["719.lean"], "erdos_719")
    prefix = "∀ r : ℕ, 2 ≤ r → ∀ (n : ℕ) (H : Finset (Finset (Fin n))),"
    require(stmt.startswith(prefix), "Unexpected upstream quantifiers")
    body = stmt[len(prefix):]

    source = (formal / "RaizClosure.lean").read_text()
    for target,condition in [
            ("erdos_719_few_branches"," FewSchedule r (simplices H r) →")]:
        require(statement(source,target) == prefix + condition + body, "Condition or restricted conclusion changed")
        print(f"Five definitions and the restricted #719 conclusion match Formal Conjectures at {rev}.")
        print("Inserted hypothesis only:", condition.strip())

def audit(log):
    actual = set()
    for line in log.read_text().splitlines():
        m = re.fullmatch(r"'([^']+)' (depends on axioms: \[(.*?)\]|does not depend on any axioms)", line)
        if not m:
            require(not line.strip(), "Unparsed axiom report: " + line)
            continue
        actual.add(m[1])
        used = set(m[3].split(", ")) if m[3] else set()
        require(used <= {"propext", "Classical.choice", "Quot.sound"}, line)
    require(actual == reports, f"Unexpected or missing reports {actual ^ reports}")
    print(f"{len(actual)} reports checked. Only standard axioms.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--upstream", action="store_true")
    parser.add_argument("--source-dir", type=Path)
    parser.add_argument("--axioms", type=Path)
    args = parser.parse_args()
    if args.upstream or args.source_dir:
        compare(args.source_dir)
    if args.axioms:
        audit(args.axioms)
    if not any((args.upstream, args.source_dir, args.axioms)):
        parser.error("Choose --upstream, --source-dir or --axioms.")
