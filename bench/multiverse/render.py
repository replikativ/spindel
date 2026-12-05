"""Render a showcase CSV as an animated GIF. Requires Pillow and DejaVu Sans."""
import argparse
import csv
import math
from bisect import bisect_right

from PIL import Image, ImageDraw, ImageFont


def read_trace(path):
    with open(path, newline="") as stream:
        rows = [{k: int(v) for k, v in row.items()} for row in csv.DictReader(stream)]
    times = [r["elapsed_ns"] / 1e9 for r in rows]
    if len(times) < 2 or times != sorted(times) or rows[-1]["live"] != 0:
        raise ValueError("Expected a complete, time-ordered showcase recording")
    rates = []
    for i, t in enumerate(times):
        if t - times[0] < 1:
            rates.append(None)
            continue
        j = bisect_right(times, t - 1) - 1
        rates.append((rows[i]["settled_candidates"] - rows[j]["settled_candidates"])
                     / (t - times[j]))
    return rows, times, rates


def render(source, output, speed):
    rows, times, rates = read_trace(source)
    duration = times[-1]
    heap = [r["heap_bytes"] / 2**20 for r in rows]
    live = [r["live"] for r in rows]
    bg, ink, muted, grid = "#101c23", "#eff5ed", "#aec2c4", "#33464c"
    fonts = {size: ImageFont.truetype("DejaVuSans.ttf", size) for size in (13, 15, 18, 25)}
    left, right = 228, 796

    def x(t):
        return left + (right - left) * t / duration

    rate_max = max(1000, math.ceil(max((v or 0 for v in rates)) / 1000) * 1000)
    panels = [(rates, rate_max, "#92e2ab", "Settled candidates", "per second"),
              (live, max(1, max(live)), "#79c6ff", "Live children", "worlds"),
              (heap, max(64, math.ceil(max(heap) / 64) * 64), "#efbd7f",
               "JVM heap", "MiB used")]
    frames = []
    frame_ms = 100
    frame_count = max(1, math.ceil(duration * 1000 / speed / frame_ms))
    for frame in range(frame_count + 1):
        i = max(0, bisect_right(times, frame / frame_count * duration) - 1)
        canvas = Image.new("RGB", (820, 348), bg)
        draw = ImageDraw.Draw(canvas)
        draw.text((22, 13), "Fork many worlds. Adopt one.", font=fonts[25], fill=ink)
        draw.text((22, 48), f"Spindel   /   JVM     ·     {speed:g}× playback", font=fonts[15], fill=muted)
        draw.text((right, 24), f'{rows[i]["settled_candidates"]:,} settled', anchor="ra",
                  font=fonts[18], fill=ink)
        for panel, (series, upper, color, label, unit) in enumerate(panels):
            top = 83 + panel * 72
            bottom = top + 46
            draw.text((22, top), label, font=fonts[15], fill=ink)
            value = "…" if series[i] is None else f"{series[i]:,.0f}"
            draw.text((22, top + 22), f"{value} {unit}", font=fonts[15], fill=color)
            for y in (top, bottom):
                draw.line((left, y, right, y), fill=grid)
            draw.text((left - 6, top), f"{upper:,}", anchor="ra", font=fonts[13], fill=muted)
            points = [(x(times[j]), bottom - (bottom - top) * series[j] / upper)
                      for j in range(i + 1) if series[j] is not None]
            if len(points) >= 2:
                draw.line(points, fill=color, width=2)
        # An increment marks a sampling interval containing collection time.
        for j in range(1, i + 1):
            if rows[j]["gc_ms"] > rows[j - 1]["gc_ms"]:
                draw.point((round(x(times[j])), 284), fill="#efbd7f")
                draw.line((x(times[j]), 283, x(times[j]), 288), fill="#efbd7f")
        draw.text((22, 277), "GC activity", font=fonts[13], fill=muted)
        draw.text((left, 303), "0 s", font=fonts[13], fill=muted)
        draw.text((right, 303), f"{duration:.1f} s elapsed", anchor="ra", font=fonts[13], fill=muted)
        frames.append(canvas.convert("P", palette=Image.Palette.ADAPTIVE, colors=64))
    frames[0].save(output, save_all=True, append_images=frames[1:], loop=0,
                   duration=[frame_ms] * (len(frames) - 1) + [1400], optimize=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("csv")
    parser.add_argument("gif")
    parser.add_argument("--speed", type=int, default=6, choices=range(1, 61), metavar="1..60")
    args = parser.parse_args()
    render(args.csv, args.gif, args.speed)
