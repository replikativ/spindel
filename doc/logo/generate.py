# Spindel logo set: python3 generate.py doc/logo
# Palette: cold #2689FF, hot #FF4B35, graphite #0C1321, steel #E6EDF3.
import sys, os
COLD, HOT, GRAPHITE, STEEL = "#2689FF", "#FF4B35", "#0C1321", "#E6EDF3"
out = sys.argv[1]; os.makedirs(out, exist_ok=True)

def shaft(cx, top, neck, base_top, bottom, hw):
    """A slim point, a straight rod and a weighted base (the drop spindle's whorl)."""
    return (f"M{cx} {top}c{hw*0.61:g} 0 {hw} {neck-top} {hw} {neck-top}V{base_top}"
            f"c0 0 {hw*4.66:g} {bottom-base_top} {-hw} {bottom-base_top}"
            f"{-hw*5.66:g} 0 {-hw} {base_top-bottom} {-hw} {base_top-bottom}V{neck}"
            f"c0 0 {hw*0.39:g} {top-neck} {hw} {top-neck}Z")

def bands(cid, lens, tops, thick, slope, colors, x0, x1, cx):
    """Wide diagonal bands clipped to a spindle-shaped outline: the band ends
    follow the outline, as yarn wound on a cop does."""
    out = [f'<clipPath id="{cid}"><path d="{lens}"/></clipPath><g clip-path="url(#{cid})">']
    for t, c in zip(tops, colors):
        yl, yr = t + (x0-cx)*slope, t + (x1-cx)*slope
        out.append(f'<path d="M{x0} {yl:g}L{x1} {yr:g}V{yr+thick:g}L{x0} {yl+thick:g}Z" fill="{c}"/>')
    out.append("</g>")
    return "".join(out)

def logo(tile=True, ink=STEEL):
    body = (f'<path d="{shaft(80, 12, 44, 118, 148, 6)}" fill="{ink}"/>'
            + bands("l", "M80 22C120 50 118 108 80 136C42 108 40 50 80 22Z", [37, 59, 81, 103], 14, 0.43, [COLD, HOT, COLD, HOT], 40, 120, 80)
            + f'<path d="M43 26A65 65 0 0 0 26 116" fill="none" stroke="{COLD}" stroke-width="5" stroke-linecap="round"/>'
            + f'<path d="M117 134A65 65 0 0 0 134 44" fill="none" stroke="{HOT}" stroke-width="5" stroke-linecap="round"/>')
    bg = f'<rect width="160" height="160" rx="16" fill="{GRAPHITE}"/>' if tile else ""
    return f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 160 160">{bg}{body}</svg>\n'

def icon():
    # minified for 16-48 px: no arcs, three thicker bands, wider shaft
    body = (f'<path d="{shaft(50, 8, 26, 70, 92, 6)}" fill="{STEEL}"/>'
            + bands("i", "M50 10C76 30 76 68 50 88C24 68 24 30 50 10Z", [21, 42, 63], 14, 0.45, [COLD, HOT, COLD], 24, 76, 50))
    return (f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 100 100">'
            f'<rect width="100" height="100" rx="18" fill="{GRAPHITE}"/>{body}</svg>\n')

files = {
  "spindel-logo.svg": logo(),
  "spindel-mark-dark.svg": logo(tile=False, ink=STEEL),      # for dark backgrounds
  "spindel-mark-light.svg": logo(tile=False, ink=GRAPHITE),  # for light backgrounds
  "spindel-icon.svg": icon(),
}
for name, s in files.items():
    open(os.path.join(out, name), "w").write(s)

