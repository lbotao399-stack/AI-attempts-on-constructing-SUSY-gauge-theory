// Standalone Node exact replay of physical two-hole Gram bounds.
let checks=0; function ck(p){if(!p)throw Error("exact check failed");checks++;}
const S=144n, err=S/12n, pz=0n;
function psd(a,b,c){return a>=0n&&c>=0n&&a*c>=b*b;}
// 99/100-2/30 > 9/10, two-strip relative increment 1/27,
// and 1/(9sqrt(2)) < 1/12.
ck(99*30*10-2*100*10>9*100*30);
ck(27*10===30*9);
ck(12*12<2*9*9);
ck(36n-12n-3n===21n&&21n*48n===7n*144n);
for(let seed=0;seed<128;seed++){
  // Three configurations and their reflected mates, with positive weights.
  const f=[];
  for(let j=0;j<3;j++){
    const q=(k)=>BigInt(((seed+3)*(j+7)*(k+13)+7*k)%11)-5n;
    const a=q(0), b=q(1), c=q(2), d=q(3), u=q(4), v=q(5), w=BigInt(j+1);
    const e2=a*a+b*b+c*c+d*d;
    ck(e2<=err*err&&u*u<=err*err&&v*v<=err*err);
    f.push([a,b,c,d,u,v,w],[a,c,b,d,v,u,w]);
  }
  let w0=pz, k00=pz,k01=pz,k11=pz, ev=pz, v0=pz;
  for(const [a,b,c,d,u,v,w] of f){
    const M=S/2n, det=(M+a)*(M+d)-b*c;
    ck(det>=S*S/4n-S*err-err*err);
    w0+=w; k00+=w*(M+a);k01+=w*b;k11+=w*(M+d);
    ev+=w*(det+u*v);v0+=w*u;
  }
  const floor=5n*S/12n;
  ck(psd(k00-w0*floor,k01,k11-w0*floor));
  ck(ev*w0-v0*v0>=7n*w0*w0*S*S/48n);
}
console.log(checks + ' exact assertions passed');

