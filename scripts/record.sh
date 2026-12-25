# Shared by the compare scripts; run from the repository root.

# record <folder>: runs the jobs on standard input, JOBS (four) at a time. Each line is a name, a script and its arguments;
# the script also gets the file to write, <folder>/<name>.json.
record() {
  mkdir -p "$1"
  # the container removes the old files itself: Docker on a Mac can miss what has just been removed outside
  scripts/node.sh bash -c '
    rm -f "$1"/*.json "$1"/*.log
    job() { out=$1/$2; shift 2; node "$@" "$out.json" > "$out.log" 2>&1 || { echo "$out failed"; tail -5 "$out.log"; exit 1; }; }
    export -f job
    printf "%s\n" "$2" | xargs -P "$3" -L 1 bash -c "job \"\$@\"" _ "$1"' _ "$1" "$(cat)" "${JOBS:-4}"
}

# replay <arguments>: builds the replay tool and runs it.
replay() { scripts/lean.sh bash -c 'lake build replay >/dev/null && .lake/build/bin/replay "$@"' _ "$@"; }
