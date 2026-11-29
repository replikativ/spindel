# v2 DOM browser acceptance

Run `bin/test-dom-browser` from a checkout with the Clojure CLI, Node 22 or
newer, and Chromium installed. Set `CHROMIUM=/path/to/chromium` to select
a binary. The command compiles the fixture with advanced optimization,
serves it on loopback, and drives headless Chromium through DevTools.
Each scenario reports a pass or exits with the failed assertion.
