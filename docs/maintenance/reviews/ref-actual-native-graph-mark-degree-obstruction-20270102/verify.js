// Exact finite occupation grading for all S,T on 6 labels, all words up to length 4.
const n=6, mask=(1<<n)-1;
let checks=0;
function parity(x){let p=0;while(x){p^=1;x&=x-1;}return p;}
function count(x){let p=0;while(x){p++;x&=x-1;}return p;}
function act(S,T,i){let occ=(T>>i)&1, create=(S>>i)&1;if(occ===create)return null;return [T^(1<<i),parity(T&((1<<i)-1))?-1:1];}
for(let S=0;S<=mask;S++)for(let T=0;T<=mask;T++){
 function walk(U,r){if(U===S){if(count(S^T)!==r)throw Error("grade");checks++;}if(r===4)return;for(let i=0;i<n;i++){let a=act(S,U,i);if(a)walk(a[0],r+1);}}
 walk(T,0);
}
const G=[[1,1,1],[1,-1,-1],[-1,1,-1],[-1,-1,1]];
if([0,1,2].some(i=>G.reduce((s,g)=>s+g[i],0)!==0))throw Error("Haar");
console.log("Exact nonzero-bra words:",checks,"; adjoint signed subgroup sum zero.");
