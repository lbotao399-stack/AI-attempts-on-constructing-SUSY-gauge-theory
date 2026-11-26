"""Check the link-plane site and oriented-edge identities in small periodic dimensions."""
from math import ceil


def copy(label, width, base, x):
    return base + label*width + (x-base if label%2==0 else width-1-(x-base))


def main():
    checked = 0
    margins = 0
    for fine in [1,3,5]:
        for multiple in [1,3,5,7,9]:
            for cells in [2,4,6]:
                period = fine * multiple * cells
                for offset in range(multiple):
                    for local in range(multiple):
                        images=set()
                        for coarse in range(cells):
                            j = offset + coarse*multiple + (local if coarse%2==0 else multiple-1-local)
                            assert j%(cells*multiple) not in images
                            images.add(j%(cells*multiple))
                            assert (j-offset-local)%2==coarse%2
                            for x in range(fine+1):
                                origin=copy(offset+local,fine,0,x)
                                assert (copy(coarse,multiple*fine,offset*fine,origin)-copy(j,fine,0,x))%period==0
                                checked+=1
                for margin in range(1, fine+1):
                    for x in range(multiple*fine):
                        bad=sum(not (margin <= (x-offset*fine)%(multiple*fine) < multiple*fine-margin) for offset in range(multiple))
                        assert bad<=2*ceil(margin/fine)
                        margins+=1
    print(checked,'affine-copy comparisons and',margins,'exact bad-offset counts passed')


if __name__=='__main__':
    main()
