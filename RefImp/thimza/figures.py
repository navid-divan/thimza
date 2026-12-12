import csv
import os

import matplotlib

matplotlib.use("Agg")
import matplotlib.pyplot as plt

COLORS = ("#0072B2", "#E69F00", "#009E73", "#CC79A7", "#D55E00")
MARKERS = ("o", "s", "^", "D", "v")
STYLES = ("-", "--", "-.", ":", (0, (5, 1)))
INK = "#222222"
MUTED = "#555555"
GRID = "#DDDDDD"
LEVEL_NAMES = ("Thimza-I", "Thimza-III", "Thimza-V")

plt.rcParams.update({
    "font.size": 8, "axes.labelsize": 8, "axes.titlesize": 8, "legend.fontsize": 7,
    "xtick.labelsize": 7, "ytick.labelsize": 7, "axes.edgecolor": MUTED,
    "axes.labelcolor": INK, "xtick.color": MUTED, "ytick.color": MUTED, "text.color": INK,
    "lines.linewidth": 1.2, "lines.markersize": 4, "pdf.fonttype": 42,
})


def _read(path):
    with open(path, newline="") as handle:
        return list(csv.DictReader(handle))


def _axis(ax, xlabel, ylabel):
    ax.set_xscale("log", base=2)
    ax.set_yscale("log")
    ax.grid(True, which="major", color=GRID, linewidth=0.6)
    ax.set_axisbelow(True)
    for side in ("top", "right"):
        ax.spines[side].set_visible(False)
    ax.set_xlabel(xlabel)
    ax.set_ylabel(ylabel)


def fig_rounds(results, out):
    rows = _read(os.path.join(results, "rounds.csv"))
    phases = (("round_1", "Round 1"), ("round_2", "Round 2"), ("round_3", "Round 3"),
              ("combine", "Combine"), ("verify", "Verify"))
    fig, axes = plt.subplots(1, 3, figsize=(6.5, 2.6), sharey=True)
    for ax, level in zip(axes, LEVEL_NAMES):
        for idx, (key, label) in enumerate(phases):
            pts = sorted((int(r["t"]), float(r["median_ms"])) for r in rows
                         if r["parameter_set"] == level and r["phase"] == key)
            if pts:
                ax.plot([p[0] for p in pts], [p[1] for p in pts], color=COLORS[idx],
                        marker=MARKERS[idx], linestyle=STYLES[idx], label=label)
        _axis(ax, "signers $t$", "time (ms)" if level == LEVEL_NAMES[0] else "")
        ax.set_title(level)
    handles, labels = axes[0].get_legend_handles_labels()
    fig.legend(handles, labels, loc="lower center", ncol=len(labels), frameon=False,
               bbox_to_anchor=(0.5, 0.0))
    fig.tight_layout(rect=(0, 0.1, 1, 1))
    path = os.path.join(out, "fig_rounds_time.pdf")
    fig.savefig(path)
    plt.close(fig)
    return path


def fig_comm(results, out):
    rows = _read(os.path.join(results, "sizes.csv"))
    fig, ax = plt.subplots(figsize=(3.2, 2.4))
    for idx, level in enumerate(LEVEL_NAMES):
        pts = sorted((int(r["t"]), int(r["received_total_msg32"]), int(r["sent_total"]))
                     for r in rows if r["parameter_set"] == level)
        ax.plot([p[0] for p in pts], [p[1] for p in pts], color=COLORS[idx],
                marker=MARKERS[idx], linestyle="-", label=level + " received")
        ax.plot([p[0] for p in pts], [p[2] for p in pts], color=COLORS[idx],
                marker=MARKERS[idx], linestyle="--", markerfacecolor="white",
                label=level + " sent")
    _axis(ax, "signers $t$", "bytes per signer and session")
    ax.legend(loc="upper left", frameon=False, ncol=1)
    fig.tight_layout()
    path = os.path.join(out, "fig_comm.pdf")
    fig.savefig(path)
    plt.close(fig)
    return path


def fig_network(results, out):
    rows = _read(os.path.join(results, "network.csv"))
    fig, ax = plt.subplots(figsize=(3.2, 2.4))
    for idx, (link, label) in enumerate((("loopback", "Loopback"), ("lan", "LAN"),
                                         ("wan", "WAN"))):
        pts = sorted((int(r["t"]), float(r["elapsed_ms"])) for r in rows
                     if r["link"] == link and r["scenario"] == "honest")
        if pts:
            ax.plot([p[0] for p in pts], [p[1] for p in pts], color=COLORS[idx],
                    marker=MARKERS[idx], linestyle=STYLES[idx], label=label)
    _axis(ax, "signers $t$", "session time (ms)")
    ax.legend(loc="upper left", frameon=False)
    fig.tight_layout()
    path = os.path.join(out, "fig_network.pdf")
    fig.savefig(path)
    plt.close(fig)
    return path


def make_all(results, out):
    os.makedirs(out, exist_ok=True)
    paths = []
    for maker, name in ((fig_rounds, "rounds.csv"), (fig_comm, "sizes.csv"),
                        (fig_network, "network.csv")):
        if os.path.exists(os.path.join(results, name)):
            paths.append(maker(results, out))
    return paths
