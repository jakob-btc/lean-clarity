// Starts an empty simulated chain on the official VM.
import { initSimnet } from "@stacks/clarinet-sdk";
import fs from "fs";
import path from "path";

export async function start() {
  const log = console.log;
  console.log = () => {}; // the simulator prints every event
  const dir = fs.mkdtempSync("/tmp/sim-");
  fs.mkdirSync(path.join(dir, "settings"));
  fs.writeFileSync(path.join(dir, "Clarinet.toml"), '[project]\nname="replay"\ntelemetry=false\n');
  // The public Clarinet devnet mnemonic; it only names the simulated deployer.
  fs.writeFileSync(path.join(dir, "settings/Devnet.toml"), '[network]\nname="devnet"\n[accounts.deployer]\nmnemonic="twice kind fence tip hidden tilt action fragile skin nothing glory cousin green tomorrow spring wrist shed math olympic multiply hip blue scout claw"\nbalance=100000000000000\n');
  const sim = await initSimnet(path.join(dir, "Clarinet.toml"));
  return { sim, log };
}
