# Security

## A false proof

A bug that lets lean-clarity prove something false about a contract, such as a call that ends differently than on the VM, can hide a
real problem in that contract. Please report it
privately, not in a public issue: open the **Security** tab of this repository and choose **Report a vulnerability**. Include the
contract, the statement and, if you can, the call that shows the statement is wrong on the VM.

A [known difference from the VM](docs/model.md#known-differences-from-the-vm) isn't a vulnerability, and can be discussed in public.

Fixes go into the latest version only.

## A bug in the hBTC contracts

Report it through [Hermetica's bug bounty](https://immunefi.com/bug-bounty/hermetica/information/), not here.
