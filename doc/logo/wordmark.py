"""Spindel wordmark: the tile-less mark followed by "Spindel" in IBM Plex Sans,
converted to outlines so it renders the same without the font installed.

    python3 doc/logo/wordmark.py <IBM Plex Sans variable TTF> doc/logo [weight]

The font is OFL-licensed: github.com/google/fonts/tree/main/ofl/ibmplexsans."""
import os, re, sys
from fontTools.ttLib import TTFont
from fontTools.varLib.instancer import instantiateVariableFont
from fontTools.pens.svgPathPen import SVGPathPen
from fontTools.pens.transformPen import TransformPen

GRAPHITE, STEEL = "#0C1321", "#E6EDF3"
font_path, out = sys.argv[1], sys.argv[2]
weight = int(sys.argv[3]) if len(sys.argv) > 3 else 600
font = instantiateVariableFont(TTFont(font_path), {"wght": weight, "wdth": 100})
glyphs, cmap = font.getGlyphSet(), font.getBestCmap()
upm, cap = font["head"].unitsPerEm, font["OS/2"].sCapHeight

def text_path(text, x, baseline, cap_px, tracking=0.0):
    s = cap_px / cap
    pen = SVGPathPen(glyphs, lambda v: f"{v:.1f}".rstrip("0").rstrip("."))
    for ch in text:
        g = cmap[ord(ch)]
        glyphs[g].draw(TransformPen(pen, (s, 0, 0, -s, x, baseline)))
        x += (glyphs[g].width + tracking * upm) * s
    return pen.getCommands(), x

def mark_body(variant):
    svg = open(os.path.join(out, f"spindel-mark-{variant}.svg")).read()
    return re.search(r"<svg[^>]*>(.*)</svg>", svg, re.S).group(1)

for variant, ink in (("light", GRAPHITE), ("dark", STEEL)):
    d, end = text_path("Spindel", 168, 112, 64, tracking=-0.01)
    width = round(end + 12)
    svg = (f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 {width} 160">'
           f'{mark_body(variant)}<path d="{d}" fill="{ink}"/></svg>\n')
    open(os.path.join(out, f"spindel-wordmark-{variant}.svg"), "w").write(svg)
