import Section6Pilot.SlotCheckFast
import Section6Pilot.IndexBasic35616
namespace Section6Pilot.Attach35616
open C21 C21.Graph Finset Section6Pilot.Hub Section6Pilot.Route Section6Pilot.Joint
open Family Section6Pilot.Membership IndexBasic IndexBasic.Mask35616 SlotCheck SlotCheckFast
set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
def raw : List Raw := [[7, 104, 16], [7, 40, 80], [7, 40, 16, 64], [7, 72, 48], [7, 8, 112], [7, 8, 48, 64], [7, 72, 16, 32], [7, 8, 80, 32], [7, 8, 16, 96], [7, 8, 16, 32, 64], [11, 100, 16], [11, 36, 80], [11, 36, 16, 64], [11, 68, 48], [11, 4, 112], [11, 4, 48, 64], [11, 68, 16, 32], [11, 4, 80, 32], [11, 4, 16, 96], [11, 4, 16, 32, 64], [19, 100, 8], [19, 36, 72], [19, 36, 8, 64], [19, 68, 40], [19, 4, 104], [19, 4, 40, 64], [19, 68, 8, 32], [19, 4, 72, 32], [19, 4, 8, 96], [19, 4, 8, 32, 64], [3, 100, 8, 16], [3, 36, 72, 16], [3, 36, 8, 80], [3, 36, 8, 16, 64], [3, 68, 40, 16], [3, 4, 104, 16], [3, 4, 40, 80], [3, 4, 40, 16, 64], [3, 68, 8, 48], [3, 4, 72, 48], [3, 4, 8, 112], [3, 4, 8, 48, 64], [3, 68, 8, 16, 32], [3, 4, 72, 16, 32], [3, 4, 8, 80, 32], [3, 4, 8, 16, 96], [3, 4, 8, 16, 32, 64], [37, 74, 16], [37, 10, 80], [37, 10, 16, 64], [5, 74, 48], [5, 10, 112], [5, 10, 48, 64], [5, 74, 16, 32], [5, 10, 80, 32], [5, 10, 16, 96], [5, 10, 16, 32, 64], [37, 82, 8], [37, 18, 72], [37, 18, 8, 64], [5, 82, 40], [5, 18, 104], [5, 18, 40, 64], [5, 82, 8, 32], [5, 18, 72, 32], [5, 18, 8, 96], [5, 18, 8, 32, 64], [37, 66, 8, 16], [37, 2, 72, 16], [37, 2, 8, 80], [37, 2, 8, 16, 64], [5, 66, 40, 16], [5, 2, 104, 16], [5, 2, 40, 80], [5, 2, 40, 16, 64], [5, 66, 8, 48], [5, 2, 72, 48], [5, 2, 8, 112], [5, 2, 8, 48, 64], [5, 66, 8, 16, 32], [5, 2, 72, 16, 32], [5, 2, 8, 80, 32], [5, 2, 8, 16, 96], [5, 2, 8, 16, 32, 64], [41, 70, 16], [41, 6, 80], [41, 6, 16, 64], [9, 70, 48], [9, 6, 112], [9, 6, 48, 64], [9, 70, 16, 32], [9, 6, 80, 32], [9, 6, 16, 96], [9, 6, 16, 32, 64], [49, 70, 8], [49, 6, 72], [49, 6, 8, 64], [17, 70, 40], [17, 6, 104], [17, 6, 40, 64], [17, 70, 8, 32], [17, 6, 72, 32], [17, 6, 8, 96], [17, 6, 8, 32, 64], [33, 70, 8, 16], [33, 6, 72, 16], [33, 6, 8, 80], [33, 6, 8, 16, 64], [1, 70, 40, 16], [1, 6, 104, 16], [1, 6, 40, 80], [1, 6, 40, 16, 64], [1, 70, 8, 48], [1, 6, 72, 48], [1, 6, 8, 112], [1, 6, 8, 48, 64], [1, 70, 8, 16, 32], [1, 6, 72, 16, 32], [1, 6, 8, 80, 32], [1, 6, 8, 16, 96], [1, 6, 8, 16, 32, 64], [41, 82, 4], [41, 18, 68], [41, 18, 4, 64], [9, 82, 36], [9, 18, 100], [9, 18, 36, 64], [9, 82, 4, 32], [9, 18, 68, 32], [9, 18, 4, 96], [9, 18, 4, 32, 64], [41, 66, 4, 16], [41, 2, 68, 16], [41, 2, 4, 80], [41, 2, 4, 16, 64], [9, 66, 36, 16], [9, 2, 100, 16], [9, 2, 36, 80], [9, 2, 36, 16, 64], [9, 66, 4, 48], [9, 2, 68, 48], [9, 2, 4, 112], [9, 2, 4, 48, 64], [9, 66, 4, 16, 32], [9, 2, 68, 16, 32], [9, 2, 4, 80, 32], [9, 2, 4, 16, 96], [9, 2, 4, 16, 32, 64], [49, 74, 4], [49, 10, 68], [49, 10, 4, 64], [17, 74, 36], [17, 10, 100], [17, 10, 36, 64], [17, 74, 4, 32], [17, 10, 68, 32], [17, 10, 4, 96], [17, 10, 4, 32, 64], [33, 74, 4, 16], [33, 10, 68, 16], [33, 10, 4, 80], [33, 10, 4, 16, 64], [1, 74, 36, 16], [1, 10, 100, 16], [1, 10, 36, 80], [1, 10, 36, 16, 64], [1, 74, 4, 48], [1, 10, 68, 48], [1, 10, 4, 112], [1, 10, 4, 48, 64], [1, 74, 4, 16, 32], [1, 10, 68, 16, 32], [1, 10, 4, 80, 32], [1, 10, 4, 16, 96], [1, 10, 4, 16, 32, 64], [49, 66, 4, 8], [49, 2, 68, 8], [49, 2, 4, 72], [49, 2, 4, 8, 64], [17, 66, 36, 8], [17, 2, 100, 8], [17, 2, 36, 72], [17, 2, 36, 8, 64], [17, 66, 4, 40], [17, 2, 68, 40], [17, 2, 4, 104], [17, 2, 4, 40, 64], [17, 66, 4, 8, 32], [17, 2, 68, 8, 32], [17, 2, 4, 72, 32], [17, 2, 4, 8, 96], [17, 2, 4, 8, 32, 64], [33, 82, 4, 8], [33, 18, 68, 8], [33, 18, 4, 72], [33, 18, 4, 8, 64], [1, 82, 36, 8], [1, 18, 100, 8], [1, 18, 36, 72], [1, 18, 36, 8, 64], [1, 82, 4, 40], [1, 18, 68, 40], [1, 18, 4, 104], [1, 18, 4, 40, 64], [1, 82, 4, 8, 32], [1, 18, 68, 8, 32], [1, 18, 4, 72, 32], [1, 18, 4, 8, 96], [1, 18, 4, 8, 32, 64], [33, 66, 4, 8, 16], [33, 2, 68, 8, 16], [33, 2, 4, 72, 16], [33, 2, 4, 8, 80], [33, 2, 4, 8, 16, 64], [1, 66, 36, 8, 16], [1, 2, 100, 8, 16], [1, 2, 36, 72, 16], [1, 2, 36, 8, 80], [1, 2, 36, 8, 16, 64], [1, 66, 4, 40, 16], [1, 2, 68, 40, 16], [1, 2, 4, 104, 16], [1, 2, 4, 40, 80], [1, 2, 4, 40, 16, 64], [1, 66, 4, 8, 48], [1, 2, 68, 8, 48], [1, 2, 4, 72, 48], [1, 2, 4, 8, 112], [1, 2, 4, 8, 48, 64], [1, 66, 4, 8, 16, 32], [1, 2, 68, 8, 16, 32], [1, 2, 4, 72, 16, 32], [1, 2, 4, 8, 80, 32], [1, 2, 4, 8, 16, 96]]
def lookup : Nat → Option Selector.Spec
  | 469 => some ⟨false,112,15⟩
  | 470 => some ⟨true,112,15⟩
  | 471 => some ⟨false,112,13⟩
  | 472 => some ⟨true,112,13⟩
  | 473 => some ⟨false,112,11⟩
  | 474 => some ⟨true,112,11⟩
  | 475 => some ⟨false,112,9⟩
  | 476 => some ⟨true,112,9⟩
  | 477 => some ⟨false,112,7⟩
  | 478 => some ⟨true,112,7⟩
  | 479 => some ⟨false,112,5⟩
  | 480 => some ⟨true,112,5⟩
  | 481 => some ⟨false,112,3⟩
  | 482 => some ⟨true,112,3⟩
  | 483 => some ⟨false,112,1⟩
  | 484 => some ⟨true,112,1⟩
  | 485 => some ⟨false,104,23⟩
  | 486 => some ⟨true,104,23⟩
  | 487 => some ⟨false,104,21⟩
  | 488 => some ⟨true,104,21⟩
  | 489 => some ⟨false,104,19⟩
  | 490 => some ⟨true,104,19⟩
  | 491 => some ⟨false,104,17⟩
  | 492 => some ⟨true,104,17⟩
  | 493 => some ⟨false,104,7⟩
  | 494 => some ⟨true,104,7⟩
  | 495 => some ⟨false,104,5⟩
  | 496 => some ⟨true,104,5⟩
  | 497 => some ⟨false,104,3⟩
  | 498 => some ⟨true,104,3⟩
  | 499 => some ⟨false,104,1⟩
  | 500 => some ⟨true,104,1⟩
  | 501 => some ⟨false,100,27⟩
  | 502 => some ⟨true,100,27⟩
  | 503 => some ⟨false,100,25⟩
  | 504 => some ⟨true,100,25⟩
  | 505 => some ⟨false,100,19⟩
  | 506 => some ⟨true,100,19⟩
  | 507 => some ⟨false,100,17⟩
  | 508 => some ⟨true,100,17⟩
  | 509 => some ⟨false,100,11⟩
  | 510 => some ⟨true,100,11⟩
  | 511 => some ⟨false,100,9⟩
  | 512 => some ⟨true,100,9⟩
  | 513 => some ⟨false,100,3⟩
  | 514 => some ⟨true,100,3⟩
  | 515 => some ⟨false,100,1⟩
  | 516 => some ⟨true,100,1⟩
  | 517 => some ⟨false,88,39⟩
  | 518 => some ⟨true,88,39⟩
  | 519 => some ⟨false,88,37⟩
  | 520 => some ⟨true,88,37⟩
  | 521 => some ⟨false,88,35⟩
  | 522 => some ⟨true,88,35⟩
  | 523 => some ⟨false,88,33⟩
  | 524 => some ⟨true,88,33⟩
  | 525 => some ⟨false,88,7⟩
  | 526 => some ⟨true,88,7⟩
  | 527 => some ⟨false,88,5⟩
  | 528 => some ⟨true,88,5⟩
  | 529 => some ⟨false,88,3⟩
  | 530 => some ⟨true,88,3⟩
  | 531 => some ⟨false,88,1⟩
  | 532 => some ⟨true,88,1⟩
  | 533 => some ⟨false,84,43⟩
  | 534 => some ⟨true,84,43⟩
  | 535 => some ⟨false,84,41⟩
  | 536 => some ⟨true,84,41⟩
  | 537 => some ⟨false,84,35⟩
  | 538 => some ⟨true,84,35⟩
  | 539 => some ⟨false,84,33⟩
  | 540 => some ⟨true,84,33⟩
  | 541 => some ⟨false,84,11⟩
  | 542 => some ⟨true,84,11⟩
  | 543 => some ⟨false,84,9⟩
  | 544 => some ⟨true,84,9⟩
  | 545 => some ⟨false,84,3⟩
  | 546 => some ⟨true,84,3⟩
  | 547 => some ⟨false,84,1⟩
  | 548 => some ⟨true,84,1⟩
  | 549 => some ⟨false,82,45⟩
  | 550 => some ⟨true,82,45⟩
  | 551 => some ⟨false,82,41⟩
  | 552 => some ⟨true,82,41⟩
  | 553 => some ⟨false,82,37⟩
  | 554 => some ⟨true,82,37⟩
  | 555 => some ⟨false,82,33⟩
  | 556 => some ⟨true,82,33⟩
  | 557 => some ⟨false,82,13⟩
  | 558 => some ⟨true,82,13⟩
  | 559 => some ⟨false,82,9⟩
  | 560 => some ⟨true,82,9⟩
  | 561 => some ⟨false,82,5⟩
  | 562 => some ⟨true,82,5⟩
  | 563 => some ⟨false,82,1⟩
  | 564 => some ⟨true,82,1⟩
  | 565 => some ⟨false,81,46⟩
  | 566 => some ⟨true,81,46⟩
  | 567 => some ⟨false,81,42⟩
  | 568 => some ⟨true,81,42⟩
  | 569 => some ⟨false,81,38⟩
  | 570 => some ⟨true,81,38⟩
  | 571 => some ⟨false,81,34⟩
  | 572 => some ⟨true,81,34⟩
  | 573 => some ⟨false,81,14⟩
  | 574 => some ⟨true,81,14⟩
  | 575 => some ⟨false,81,10⟩
  | 576 => some ⟨true,81,10⟩
  | 577 => some ⟨false,81,6⟩
  | 578 => some ⟨true,81,6⟩
  | 579 => some ⟨false,81,2⟩
  | 580 => some ⟨true,81,2⟩
  | 581 => some ⟨false,76,51⟩
  | 582 => some ⟨true,76,51⟩
  | 583 => some ⟨false,76,49⟩
  | 584 => some ⟨true,76,49⟩
  | 585 => some ⟨false,76,35⟩
  | 586 => some ⟨true,76,35⟩
  | 587 => some ⟨false,76,33⟩
  | 588 => some ⟨true,76,33⟩
  | 589 => some ⟨false,76,19⟩
  | 590 => some ⟨true,76,19⟩
  | 591 => some ⟨false,76,17⟩
  | 592 => some ⟨true,76,17⟩
  | 593 => some ⟨false,76,3⟩
  | 594 => some ⟨true,76,3⟩
  | 595 => some ⟨false,76,1⟩
  | 596 => some ⟨true,76,1⟩
  | 597 => some ⟨false,74,53⟩
  | 598 => some ⟨true,74,53⟩
  | 599 => some ⟨false,74,49⟩
  | 600 => some ⟨true,74,49⟩
  | 601 => some ⟨false,74,37⟩
  | 602 => some ⟨true,74,37⟩
  | 603 => some ⟨false,74,33⟩
  | 604 => some ⟨true,74,33⟩
  | 605 => some ⟨false,74,21⟩
  | 606 => some ⟨true,74,21⟩
  | 607 => some ⟨false,74,17⟩
  | 608 => some ⟨true,74,17⟩
  | 609 => some ⟨false,74,5⟩
  | 610 => some ⟨true,74,5⟩
  | 611 => some ⟨false,74,1⟩
  | 612 => some ⟨true,74,1⟩
  | 613 => some ⟨false,73,54⟩
  | 614 => some ⟨true,73,54⟩
  | 615 => some ⟨false,73,50⟩
  | 616 => some ⟨true,73,50⟩
  | 617 => some ⟨false,73,38⟩
  | 618 => some ⟨true,73,38⟩
  | 619 => some ⟨false,73,34⟩
  | 620 => some ⟨true,73,34⟩
  | 621 => some ⟨false,73,22⟩
  | 622 => some ⟨true,73,22⟩
  | 623 => some ⟨false,73,18⟩
  | 624 => some ⟨true,73,18⟩
  | 625 => some ⟨false,73,6⟩
  | 626 => some ⟨true,73,6⟩
  | 627 => some ⟨false,73,2⟩
  | 628 => some ⟨true,73,2⟩
  | 629 => some ⟨false,70,57⟩
  | 630 => some ⟨true,70,57⟩
  | 631 => some ⟨false,70,49⟩
  | 632 => some ⟨true,70,49⟩
  | 633 => some ⟨false,70,41⟩
  | 634 => some ⟨true,70,41⟩
  | 635 => some ⟨false,70,33⟩
  | 636 => some ⟨true,70,33⟩
  | 637 => some ⟨false,70,25⟩
  | 638 => some ⟨true,70,25⟩
  | 639 => some ⟨false,70,17⟩
  | 640 => some ⟨true,70,17⟩
  | 641 => some ⟨false,70,9⟩
  | 642 => some ⟨true,70,9⟩
  | 643 => some ⟨false,70,1⟩
  | 644 => some ⟨true,70,1⟩
  | 645 => some ⟨false,69,58⟩
  | 646 => some ⟨true,69,58⟩
  | 647 => some ⟨false,69,50⟩
  | 648 => some ⟨true,69,50⟩
  | 649 => some ⟨false,69,42⟩
  | 650 => some ⟨true,69,42⟩
  | 651 => some ⟨false,69,34⟩
  | 652 => some ⟨true,69,34⟩
  | 653 => some ⟨false,69,26⟩
  | 654 => some ⟨true,69,26⟩
  | 655 => some ⟨false,69,18⟩
  | 656 => some ⟨true,69,18⟩
  | 657 => some ⟨false,69,10⟩
  | 658 => some ⟨true,69,10⟩
  | 659 => some ⟨false,69,2⟩
  | 660 => some ⟨true,69,2⟩
  | 661 => some ⟨false,56,71⟩
  | 662 => some ⟨true,56,71⟩
  | 663 => some ⟨false,56,69⟩
  | 664 => some ⟨true,56,69⟩
  | 665 => some ⟨false,56,67⟩
  | 666 => some ⟨true,56,67⟩
  | 667 => some ⟨false,56,65⟩
  | 668 => some ⟨true,56,65⟩
  | 669 => some ⟨false,56,7⟩
  | 670 => some ⟨true,56,7⟩
  | 671 => some ⟨false,56,5⟩
  | 672 => some ⟨true,56,5⟩
  | 673 => some ⟨false,56,3⟩
  | 674 => some ⟨true,56,3⟩
  | 675 => some ⟨false,56,1⟩
  | 676 => some ⟨true,56,1⟩
  | 677 => some ⟨false,52,75⟩
  | 678 => some ⟨true,52,75⟩
  | 679 => some ⟨false,52,73⟩
  | 680 => some ⟨true,52,73⟩
  | 681 => some ⟨false,52,67⟩
  | 682 => some ⟨true,52,67⟩
  | 683 => some ⟨false,52,65⟩
  | 684 => some ⟨true,52,65⟩
  | 685 => some ⟨false,52,11⟩
  | 686 => some ⟨true,52,11⟩
  | 687 => some ⟨false,52,9⟩
  | 688 => some ⟨true,52,9⟩
  | 689 => some ⟨false,52,3⟩
  | 690 => some ⟨true,52,3⟩
  | 691 => some ⟨false,52,1⟩
  | 692 => some ⟨true,52,1⟩
  | 693 => some ⟨false,50,77⟩
  | 694 => some ⟨true,50,77⟩
  | 695 => some ⟨false,50,73⟩
  | 696 => some ⟨true,50,73⟩
  | 697 => some ⟨false,50,69⟩
  | 698 => some ⟨true,50,69⟩
  | 699 => some ⟨false,50,65⟩
  | 700 => some ⟨true,50,65⟩
  | 701 => some ⟨false,50,13⟩
  | 702 => some ⟨true,50,13⟩
  | 703 => some ⟨false,50,9⟩
  | 704 => some ⟨true,50,9⟩
  | 705 => some ⟨false,50,5⟩
  | 706 => some ⟨true,50,5⟩
  | 707 => some ⟨false,50,1⟩
  | 708 => some ⟨true,50,1⟩
  | 709 => some ⟨false,49,78⟩
  | 710 => some ⟨true,49,78⟩
  | 711 => some ⟨false,49,74⟩
  | 712 => some ⟨true,49,74⟩
  | 713 => some ⟨false,49,70⟩
  | 714 => some ⟨true,49,70⟩
  | 715 => some ⟨false,49,66⟩
  | 716 => some ⟨true,49,66⟩
  | 717 => some ⟨false,49,14⟩
  | 718 => some ⟨true,49,14⟩
  | 719 => some ⟨false,49,10⟩
  | 720 => some ⟨true,49,10⟩
  | 721 => some ⟨false,49,6⟩
  | 722 => some ⟨true,49,6⟩
  | 723 => some ⟨false,49,2⟩
  | 724 => some ⟨true,49,2⟩
  | 725 => some ⟨false,44,83⟩
  | 726 => some ⟨true,44,83⟩
  | 727 => some ⟨false,44,81⟩
  | 728 => some ⟨true,44,81⟩
  | 729 => some ⟨false,44,67⟩
  | 730 => some ⟨true,44,67⟩
  | 731 => some ⟨false,44,65⟩
  | 732 => some ⟨true,44,65⟩
  | 733 => some ⟨false,44,19⟩
  | 734 => some ⟨true,44,19⟩
  | 735 => some ⟨false,44,17⟩
  | 736 => some ⟨true,44,17⟩
  | 737 => some ⟨false,44,3⟩
  | 738 => some ⟨true,44,3⟩
  | 739 => some ⟨false,44,1⟩
  | 740 => some ⟨true,44,1⟩
  | 741 => some ⟨false,42,85⟩
  | 742 => some ⟨true,42,85⟩
  | 743 => some ⟨false,42,81⟩
  | 744 => some ⟨true,42,81⟩
  | 745 => some ⟨false,42,69⟩
  | 746 => some ⟨true,42,69⟩
  | 747 => some ⟨false,42,65⟩
  | 748 => some ⟨true,42,65⟩
  | 749 => some ⟨false,42,21⟩
  | 750 => some ⟨true,42,21⟩
  | 751 => some ⟨false,42,17⟩
  | 752 => some ⟨true,42,17⟩
  | 753 => some ⟨false,42,5⟩
  | 754 => some ⟨true,42,5⟩
  | 755 => some ⟨false,42,1⟩
  | 756 => some ⟨true,42,1⟩
  | 757 => some ⟨false,41,86⟩
  | 758 => some ⟨true,41,86⟩
  | 759 => some ⟨false,41,82⟩
  | 760 => some ⟨true,41,82⟩
  | 761 => some ⟨false,41,70⟩
  | 762 => some ⟨true,41,70⟩
  | 763 => some ⟨false,41,66⟩
  | 764 => some ⟨true,41,66⟩
  | 765 => some ⟨false,41,22⟩
  | 766 => some ⟨true,41,22⟩
  | 767 => some ⟨false,41,18⟩
  | 768 => some ⟨true,41,18⟩
  | 769 => some ⟨false,41,6⟩
  | 770 => some ⟨true,41,6⟩
  | 771 => some ⟨false,41,2⟩
  | 772 => some ⟨true,41,2⟩
  | 773 => some ⟨false,38,89⟩
  | 774 => some ⟨true,38,89⟩
  | 775 => some ⟨false,38,81⟩
  | 776 => some ⟨true,38,81⟩
  | 777 => some ⟨false,38,73⟩
  | 778 => some ⟨true,38,73⟩
  | 779 => some ⟨false,38,65⟩
  | 780 => some ⟨true,38,65⟩
  | 781 => some ⟨false,38,25⟩
  | 782 => some ⟨true,38,25⟩
  | 783 => some ⟨false,38,17⟩
  | 784 => some ⟨true,38,17⟩
  | 785 => some ⟨false,38,9⟩
  | 786 => some ⟨true,38,9⟩
  | 787 => some ⟨false,38,1⟩
  | 788 => some ⟨true,38,1⟩
  | 789 => some ⟨false,37,90⟩
  | 790 => some ⟨true,37,90⟩
  | 791 => some ⟨false,37,82⟩
  | 792 => some ⟨true,37,82⟩
  | 793 => some ⟨false,37,74⟩
  | 794 => some ⟨true,37,74⟩
  | 795 => some ⟨false,37,66⟩
  | 796 => some ⟨true,37,66⟩
  | 797 => some ⟨false,37,26⟩
  | 798 => some ⟨true,37,26⟩
  | 799 => some ⟨false,37,18⟩
  | 800 => some ⟨true,37,18⟩
  | 801 => some ⟨false,37,10⟩
  | 802 => some ⟨true,37,10⟩
  | 803 => some ⟨false,37,2⟩
  | 804 => some ⟨true,37,2⟩
  | 805 => some ⟨false,28,99⟩
  | 806 => some ⟨true,28,99⟩
  | 807 => some ⟨false,28,97⟩
  | 808 => some ⟨true,28,97⟩
  | 809 => some ⟨false,28,67⟩
  | 810 => some ⟨true,28,67⟩
  | 811 => some ⟨false,28,65⟩
  | 812 => some ⟨true,28,65⟩
  | 813 => some ⟨false,28,35⟩
  | 814 => some ⟨true,28,35⟩
  | 815 => some ⟨false,28,33⟩
  | 816 => some ⟨true,28,33⟩
  | 817 => some ⟨false,28,3⟩
  | 818 => some ⟨true,28,3⟩
  | 819 => some ⟨false,28,1⟩
  | 820 => some ⟨true,28,1⟩
  | 821 => some ⟨false,26,101⟩
  | 822 => some ⟨true,26,101⟩
  | 823 => some ⟨false,26,97⟩
  | 824 => some ⟨true,26,97⟩
  | 825 => some ⟨false,26,69⟩
  | 826 => some ⟨true,26,69⟩
  | 827 => some ⟨false,26,65⟩
  | 828 => some ⟨true,26,65⟩
  | 829 => some ⟨false,26,37⟩
  | 830 => some ⟨true,26,37⟩
  | 831 => some ⟨false,26,33⟩
  | 832 => some ⟨true,26,33⟩
  | 833 => some ⟨false,26,5⟩
  | 834 => some ⟨true,26,5⟩
  | 835 => some ⟨false,26,1⟩
  | 836 => some ⟨true,26,1⟩
  | 837 => some ⟨false,25,102⟩
  | 838 => some ⟨true,25,102⟩
  | 839 => some ⟨false,25,98⟩
  | 840 => some ⟨true,25,98⟩
  | 841 => some ⟨false,25,70⟩
  | 842 => some ⟨true,25,70⟩
  | 843 => some ⟨false,25,66⟩
  | 844 => some ⟨true,25,66⟩
  | 845 => some ⟨false,25,38⟩
  | 846 => some ⟨true,25,38⟩
  | 847 => some ⟨false,25,34⟩
  | 848 => some ⟨true,25,34⟩
  | 849 => some ⟨false,25,6⟩
  | 850 => some ⟨true,25,6⟩
  | 851 => some ⟨false,25,2⟩
  | 852 => some ⟨true,25,2⟩
  | 853 => some ⟨false,22,105⟩
  | 854 => some ⟨true,22,105⟩
  | 855 => some ⟨false,22,97⟩
  | 856 => some ⟨true,22,97⟩
  | 857 => some ⟨false,22,73⟩
  | 858 => some ⟨true,22,73⟩
  | 859 => some ⟨false,22,65⟩
  | 860 => some ⟨true,22,65⟩
  | 861 => some ⟨false,22,41⟩
  | 862 => some ⟨true,22,41⟩
  | 863 => some ⟨false,22,33⟩
  | 864 => some ⟨true,22,33⟩
  | 865 => some ⟨false,22,9⟩
  | 866 => some ⟨true,22,9⟩
  | 867 => some ⟨false,22,1⟩
  | 868 => some ⟨true,22,1⟩
  | 869 => some ⟨false,21,106⟩
  | 870 => some ⟨true,21,106⟩
  | 871 => some ⟨false,21,98⟩
  | 872 => some ⟨true,21,98⟩
  | 873 => some ⟨false,21,74⟩
  | 874 => some ⟨true,21,74⟩
  | 875 => some ⟨false,21,66⟩
  | 876 => some ⟨true,21,66⟩
  | 877 => some ⟨false,21,42⟩
  | 878 => some ⟨true,21,42⟩
  | 879 => some ⟨false,21,34⟩
  | 880 => some ⟨true,21,34⟩
  | 881 => some ⟨false,21,10⟩
  | 882 => some ⟨true,21,10⟩
  | 883 => some ⟨false,21,2⟩
  | 884 => some ⟨true,21,2⟩
  | 885 => some ⟨false,19,108⟩
  | 886 => some ⟨true,19,108⟩
  | 887 => some ⟨false,19,100⟩
  | 888 => some ⟨true,19,100⟩
  | 889 => some ⟨false,19,76⟩
  | 890 => some ⟨true,19,76⟩
  | 891 => some ⟨false,19,68⟩
  | 892 => some ⟨true,19,68⟩
  | 893 => some ⟨false,19,44⟩
  | 894 => some ⟨true,19,44⟩
  | 895 => some ⟨false,19,36⟩
  | 896 => some ⟨true,19,36⟩
  | 897 => some ⟨false,19,12⟩
  | 898 => some ⟨true,19,12⟩
  | 899 => some ⟨false,19,4⟩
  | 900 => some ⟨true,19,4⟩
  | 901 => some ⟨false,14,113⟩
  | 902 => some ⟨true,14,113⟩
  | 903 => some ⟨false,14,97⟩
  | 904 => some ⟨true,14,97⟩
  | 905 => some ⟨false,14,81⟩
  | 906 => some ⟨true,14,81⟩
  | 907 => some ⟨false,14,65⟩
  | 908 => some ⟨true,14,65⟩
  | 909 => some ⟨false,14,49⟩
  | 910 => some ⟨true,14,49⟩
  | 911 => some ⟨false,14,33⟩
  | 912 => some ⟨true,14,33⟩
  | 913 => some ⟨false,14,17⟩
  | 914 => some ⟨true,14,17⟩
  | 915 => some ⟨false,14,1⟩
  | 916 => some ⟨true,14,1⟩
  | 917 => some ⟨false,13,114⟩
  | 918 => some ⟨true,13,114⟩
  | 919 => some ⟨false,13,98⟩
  | 920 => some ⟨true,13,98⟩
  | 921 => some ⟨false,13,82⟩
  | 922 => some ⟨true,13,82⟩
  | 923 => some ⟨false,13,66⟩
  | 924 => some ⟨true,13,66⟩
  | 925 => some ⟨false,13,50⟩
  | 926 => some ⟨true,13,50⟩
  | 927 => some ⟨false,13,34⟩
  | 928 => some ⟨true,13,34⟩
  | 929 => some ⟨false,13,18⟩
  | 930 => some ⟨true,13,18⟩
  | 931 => some ⟨false,13,2⟩
  | 932 => some ⟨true,13,2⟩
  | 933 => some ⟨false,11,116⟩
  | 934 => some ⟨true,11,116⟩
  | 935 => some ⟨false,11,100⟩
  | 936 => some ⟨true,11,100⟩
  | 937 => some ⟨false,11,84⟩
  | 938 => some ⟨true,11,84⟩
  | 939 => some ⟨false,11,68⟩
  | 940 => some ⟨true,11,68⟩
  | 941 => some ⟨false,11,52⟩
  | 942 => some ⟨true,11,52⟩
  | 943 => some ⟨false,11,36⟩
  | 944 => some ⟨true,11,36⟩
  | 945 => some ⟨false,11,20⟩
  | 946 => some ⟨true,11,20⟩
  | 947 => some ⟨false,11,4⟩
  | 948 => some ⟨true,11,4⟩
  | 949 => some ⟨false,7,120⟩
  | 950 => some ⟨true,7,120⟩
  | 951 => some ⟨false,7,104⟩
  | 952 => some ⟨true,7,104⟩
  | 953 => some ⟨false,7,88⟩
  | 954 => some ⟨true,7,88⟩
  | 955 => some ⟨false,7,72⟩
  | 956 => some ⟨true,7,72⟩
  | 957 => some ⟨false,7,56⟩
  | 958 => some ⟨true,7,56⟩
  | 959 => some ⟨false,7,40⟩
  | 960 => some ⟨true,7,40⟩
  | 961 => some ⟨false,7,24⟩
  | 962 => some ⟨true,7,24⟩
  | 963 => some ⟨false,7,8⟩
  | 964 => some ⟨true,7,8⟩
  | _ => none

theorem matched : Matched raw ps := by
  have h : ∀ j : Fin 234, (parts (raw.get j)).Nodup ∧ (parts (raw.get j)).toFinset = ps.get j := by intro j; fin_cases j <;> decide +kernel
  exact ⟨rfl,fun j h1 h2 => h ⟨j,h1⟩⟩

theorem bounded : raw.all (fun w => w.all (fun u => u < 128)) = true := by decide +kernel

variable {G : Graph} {T A B : Finset (Fin G.n)} {t : Fin 7 ≃ ↥T}
abbrev val (t : Fin 7 ≃ ↥T) (A B : Finset (Fin G.n)) (rest : Nat → Prop) :=
  Selector.valuation t A B ps lookup rest

theorem row1058 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 469 → positive (val t A B rest) [239] := by
  intro hv
  have hr : Selector.realizes t A B 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 469) (rev := false) (d := 112) (i := 15) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 112 7 112 = [239] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1059 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 470 → positive (val t A B rest) [5] := by
  intro hv
  have hr : Selector.realizes t B A 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 470) (rev := true) (d := 112) (i := 15) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 112 7 112 = [5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1060 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 469 → positive (val t A B rest) [249] := by
  intro hv
  have hr : Selector.realizes t A B 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 469) (rev := false) (d := 112) (i := 15) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 112 11 112 = [249] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1068 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 469 → positive (val t A B rest) [235, 243] := by
  intro hv
  have hr : Selector.realizes t A B 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 469) (rev := false) (d := 112) (i := 15) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 112 7 96 = [235, 243] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1078 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 469 → positive (val t A B rest) [323, 349] := by
  intro hv
  have hr : Selector.realizes t A B 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 469) (rev := false) (d := 112) (i := 15) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 112 6 112 = [323, 349] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1080 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 469 → positive (val t A B rest) [323, 376] := by
  intro hv
  have hr : Selector.realizes t A B 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 469) (rev := false) (d := 112) (i := 15) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 112 9 112 = [323, 376] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1082 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 469 → positive (val t A B rest) [286, 403] := by
  intro hv
  have hr : Selector.realizes t A B 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 469) (rev := false) (d := 112) (i := 15) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 112 10 112 = [286, 403] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1084 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 469 → positive (val t A B rest) [255, 259, 263] := by
  intro hv
  have hr : Selector.realizes t A B 112 15 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 469) (rev := false) (d := 112) (i := 15) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 112 19 96 = [255, 259, 263] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1241 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 472 → positive (val t A B rest) [5, 52, 78] := by
  intro hv
  have hr : Selector.realizes t B A 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 472) (rev := true) (d := 112) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 114 5 112 = [5, 52, 78] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1242 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 471 → positive (val t A B rest) [249, 323, 376] := by
  intro hv
  have hr : Selector.realizes t A B 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 471) (rev := false) (d := 112) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 234 125 114 9 112 = [249, 323, 376] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1244 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 471 → positive (val t A B rest) [329, 383, 410] := by
  intro hv
  have hr : Selector.realizes t A B 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 471) (rev := false) (d := 112) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 234 125 114 49 66 = [329, 383, 410] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1248 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 471 → positive (val t A B rest) [255, 360, 432] := by
  intro hv
  have hr : Selector.realizes t A B 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 471) (rev := false) (d := 112) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 234 125 114 100 18 = [255, 360, 432] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1250 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 471 → positive (val t A B rest) [259, 296, 437] := by
  intro hv
  have hr : Selector.realizes t A B 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 471) (rev := false) (d := 112) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 234 125 114 104 18 = [259, 296, 437] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1251 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 472 → positive (val t A B rest) [25, 62, 203] := by
  intro hv
  have hr : Selector.realizes t B A 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 472) (rev := true) (d := 112) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 114 104 18 = [25, 62, 203] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1262 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 471 → positive (val t A B rest) [275, 349, 403, 462] := by
  intro hv
  have hr : Selector.realizes t A B 112 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 471) (rev := false) (d := 112) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 234 125 114 1 112 = [275, 349, 403, 462] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1404 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 473 → positive (val t A B rest) [245] := by
  intro hv
  have hr : Selector.realizes t A B 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 473) (rev := false) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 234 123 116 11 100 = [245] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1405 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 474 → positive (val t A B rest) [11] := by
  intro hv
  have hr : Selector.realizes t B A 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 474) (rev := true) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 116 11 100 = [11] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1406 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 473 → positive (val t A B rest) [249] := by
  intro hv
  have hr : Selector.realizes t A B 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 473) (rev := false) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 234 123 116 11 112 = [249] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1410 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 473 → positive (val t A B rest) [255] := by
  intro hv
  have hr : Selector.realizes t A B 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 473) (rev := false) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 234 123 116 19 100 = [255] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1411 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 474 → positive (val t A B rest) [21] := by
  intro hv
  have hr : Selector.realizes t B A 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 474) (rev := true) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 116 19 100 = [21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1413 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 474 → positive (val t A B rest) [31] := by
  intro hv
  have hr : Selector.realizes t B A 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 474) (rev := true) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 116 3 100 = [31] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1428 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 473 → positive (val t A B rest) [239, 275] := by
  intro hv
  have hr : Selector.realizes t A B 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 473) (rev := false) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 234 123 116 3 112 = [239, 275] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1429 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 474 → positive (val t A B rest) [5, 41] := by
  intro hv
  have hr : Selector.realizes t B A 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 474) (rev := true) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 116 3 112 = [5, 41] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1431 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 474 → positive (val t A B rest) [126, 137] := by
  intro hv
  have hr : Selector.realizes t B A 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 474) (rev := true) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 116 9 100 = [126, 137] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1432 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 473 → positive (val t A B rest) [323, 376] := by
  intro hv
  have hr : Selector.realizes t A B 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 473) (rev := false) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 234 123 116 9 112 = [323, 376] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1436 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 473 → positive (val t A B rest) [286, 403] := by
  intro hv
  have hr : Selector.realizes t A B 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 473) (rev := false) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 234 123 116 10 112 = [286, 403] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1441 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 474 → positive (val t A B rest) [126, 198] := by
  intro hv
  have hr : Selector.realizes t B A 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 474) (rev := true) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 116 18 100 = [126, 198] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1469 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 474 → positive (val t A B rest) [164, 198, 216] := by
  intro hv
  have hr : Selector.realizes t B A 112 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 474) (rev := true) (d := 112) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 116 1 100 = [164, 198, 216] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1622 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 475 → positive (val t A B rest) [319] := by
  intro hv
  have hr : Selector.realizes t A B 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 475) (rev := false) (d := 112) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 234 121 118 41 70 = [319] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1624 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 475 → positive (val t A B rest) [329] := by
  intro hv
  have hr : Selector.realizes t A B 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 475) (rev := false) (d := 112) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 234 121 118 49 70 = [329] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1626 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 475 → positive (val t A B rest) [339] := by
  intro hv
  have hr : Selector.realizes t A B 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 475) (rev := false) (d := 112) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 234 121 118 33 70 = [339] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1628 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 475 → positive (val t A B rest) [356] := by
  intro hv
  have hr : Selector.realizes t A B 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 475) (rev := false) (d := 112) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 234 121 118 41 82 = [356] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1630 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 475 → positive (val t A B rest) [366] := by
  intro hv
  have hr : Selector.realizes t A B 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 475) (rev := false) (d := 112) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 234 121 118 41 66 = [366] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1644 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 475 → positive (val t A B rest) [357, 358] := by
  intro hv
  have hr : Selector.realizes t A B 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 475) (rev := false) (d := 112) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 234 121 118 41 18 = [357, 358] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1648 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 475 → positive (val t A B rest) [357, 367] := by
  intro hv
  have hr : Selector.realizes t A B 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 475) (rev := false) (d := 112) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 234 121 118 41 68 = [357, 367] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1664 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 475 → positive (val t A B rest) [239, 323, 349] := by
  intro hv
  have hr : Selector.realizes t A B 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 475) (rev := false) (d := 112) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 234 121 118 112 6 = [239, 323, 349] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1670 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 475 → positive (val t A B rest) [321, 358, 369] := by
  intro hv
  have hr : Selector.realizes t A B 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 475) (rev := false) (d := 112) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 234 121 118 41 64 = [321, 358, 369] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1676 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 475 → positive (val t A B rest) [249, 323, 376] := by
  intro hv
  have hr : Selector.realizes t A B 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 475) (rev := false) (d := 112) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 234 121 118 9 112 = [249, 323, 376] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1681 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 476 → positive (val t A B rest) [21, 153, 181] := by
  intro hv
  have hr : Selector.realizes t B A 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 476) (rev := true) (d := 112) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 118 17 100 = [21, 153, 181] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1683 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 476 → positive (val t A B rest) [25, 62, 203] := by
  intro hv
  have hr : Selector.realizes t B A 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 476) (rev := true) (d := 112) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 118 104 18 = [25, 62, 203] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1695 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 476 → positive (val t A B rest) [31, 164, 198, 216] := by
  intro hv
  have hr : Selector.realizes t B A 112 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 476) (rev := true) (d := 112) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 118 1 100 = [31, 164, 198, 216] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1858 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 477 → positive (val t A B rest) [235] := by
  intro hv
  have hr : Selector.realizes t A B 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 477) (rev := false) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 234 119 120 7 104 = [235] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1859 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 478 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 478) (rev := true) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 120 7 104 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1860 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 477 → positive (val t A B rest) [239] := by
  intro hv
  have hr : Selector.realizes t A B 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 477) (rev := false) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 234 119 120 7 112 = [239] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1861 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 478 → positive (val t A B rest) [5] := by
  intro hv
  have hr : Selector.realizes t B A 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 478) (rev := true) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 120 7 112 = [5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row1862 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 477 → positive (val t A B rest) [243] := by
  intro hv
  have hr : Selector.realizes t A B 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 477) (rev := false) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 234 119 120 7 96 = [243] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1868 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 477 → positive (val t A B rest) [236, 237] := by
  intro hv
  have hr : Selector.realizes t A B 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 477) (rev := false) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 234 119 120 7 40 = [236, 237] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1870 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 477 → positive (val t A B rest) [238, 240] := by
  intro hv
  have hr : Selector.realizes t A B 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 477) (rev := false) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 234 119 120 7 48 = [238, 240] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1880 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 477 → positive (val t A B rest) [255, 263] := by
  intro hv
  have hr : Selector.realizes t A B 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 477) (rev := false) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 234 119 120 19 96 = [255, 263] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1882 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 477 → positive (val t A B rest) [249, 275] := by
  intro hv
  have hr : Selector.realizes t A B 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 477) (rev := false) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 234 119 120 3 112 = [249, 275] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row1890 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 477 → positive (val t A B rest) [323, 349] := by
  intro hv
  have hr : Selector.realizes t A B 112 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 477) (rev := false) (d := 112) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 234 119 120 6 112 = [323, 349] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2076 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 479 → positive (val t A B rest) [282] := by
  intro hv
  have hr : Selector.realizes t A B 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 479) (rev := false) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 234 117 122 37 74 = [282] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2077 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 480 → positive (val t A B rest) [48] := by
  intro hv
  have hr : Selector.realizes t B A 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 480) (rev := true) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 122 37 74 = [48] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2078 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 479 → positive (val t A B rest) [292] := by
  intro hv
  have hr : Selector.realizes t A B 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 479) (rev := false) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 234 117 122 37 82 = [292] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2080 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 479 → positive (val t A B rest) [302] := by
  intro hv
  have hr : Selector.realizes t A B 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 479) (rev := false) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 234 117 122 37 66 = [302] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2082 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 479 → positive (val t A B rest) [383] := by
  intro hv
  have hr : Selector.realizes t A B 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 479) (rev := false) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 234 117 122 49 74 = [383] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2084 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 479 → positive (val t A B rest) [393] := by
  intro hv
  have hr : Selector.realizes t A B 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 479) (rev := false) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 234 117 122 33 74 = [393] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2088 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 479 → positive (val t A B rest) [285, 288] := by
  intro hv
  have hr : Selector.realizes t A B 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 479) (rev := false) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 234 117 122 5 74 = [285, 288] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2100 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 479 → positive (val t A B rest) [386, 389] := by
  intro hv
  have hr : Selector.realizes t A B 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 479) (rev := false) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 234 117 122 17 74 = [386, 389] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2102 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 479 → positive (val t A B rest) [386, 397] := by
  intro hv
  have hr : Selector.realizes t A B 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 479) (rev := false) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 234 117 122 36 74 = [386, 397] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2104 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 479 → positive (val t A B rest) [285, 401] := by
  intro hv
  have hr : Selector.realizes t A B 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 479) (rev := false) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 234 117 122 48 74 = [285, 401] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2119 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 480 → positive (val t A B rest) [1, 62, 73] := by
  intro hv
  have hr : Selector.realizes t B A 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 480) (rev := true) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 122 5 104 = [1, 62, 73] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2120 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 479 → positive (val t A B rest) [239, 286, 312] := by
  intro hv
  have hr : Selector.realizes t A B 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 479) (rev := false) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 234 117 122 5 112 = [239, 286, 312] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2126 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 479 → positive (val t A B rest) [245, 387, 398] := by
  intro hv
  have hr : Selector.realizes t A B 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 479) (rev := false) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 234 117 122 100 10 = [245, 387, 398] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2128 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 479 → positive (val t A B rest) [249, 286, 403] := by
  intro hv
  have hr : Selector.realizes t A B 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 479) (rev := false) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 234 117 122 112 10 = [249, 286, 403] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2130 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 479 → positive (val t A B rest) [288, 389, 405] := by
  intro hv
  have hr : Selector.realizes t A B 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 479) (rev := false) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 234 117 122 32 74 = [288, 389, 405] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2132 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 479 → positive (val t A B rest) [397, 401, 405] := by
  intro hv
  have hr : Selector.realizes t A B 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 479) (rev := false) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 234 117 122 1 74 = [397, 401, 405] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2136 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 479 → positive (val t A B rest) [255, 360, 432] := by
  intro hv
  have hr : Selector.realizes t A B 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 479) (rev := false) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 234 117 122 100 18 = [255, 360, 432] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2148 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 479 → positive (val t A B rest) [265, 371, 415, 450] := by
  intro hv
  have hr : Selector.realizes t A B 112 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 479) (rev := false) (d := 112) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 234 117 122 100 2 = [265, 371, 415, 450] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2312 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 481 → positive (val t A B rest) [255] := by
  intro hv
  have hr : Selector.realizes t A B 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 481) (rev := false) (d := 112) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 234 115 124 19 100 = [255] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2315 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 482 → positive (val t A B rest) [25] := by
  intro hv
  have hr : Selector.realizes t B A 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 482) (rev := true) (d := 112) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 124 19 104 = [25] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2326 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 481 → positive (val t A B rest) [245, 265] := by
  intro hv
  have hr : Selector.realizes t A B 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 481) (rev := false) (d := 112) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 234 115 124 3 100 = [245, 265] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2327 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 482 → positive (val t A B rest) [11, 31] := by
  intro hv
  have hr : Selector.realizes t B A 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 482) (rev := true) (d := 112) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 124 3 100 = [11, 31] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2328 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 481 → positive (val t A B rest) [235, 270] := by
  intro hv
  have hr : Selector.realizes t A B 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 481) (rev := false) (d := 112) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 234 115 124 3 104 = [235, 270] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2330 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 481 → positive (val t A B rest) [387, 415] := by
  intro hv
  have hr : Selector.realizes t A B 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 481) (rev := false) (d := 112) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 234 115 124 17 100 = [387, 415] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2342 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 481 → positive (val t A B rest) [239, 249, 275] := by
  intro hv
  have hr : Selector.realizes t A B 112 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 481) (rev := false) (d := 112) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 234 115 124 3 112 = [239, 249, 275] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2504 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 483 → positive (val t A B rest) [329] := by
  intro hv
  have hr : Selector.realizes t A B 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 483) (rev := false) (d := 112) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 234 113 126 49 70 = [329] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2517 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 484 → positive (val t A B rest) [88, 113] := by
  intro hv
  have hr : Selector.realizes t B A 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 484) (rev := true) (d := 112) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 113 126 48 70 = [88, 113] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2522 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 483 → positive (val t A B rest) [282, 393] := by
  intro hv
  have hr : Selector.realizes t A B 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 483) (rev := false) (d := 112) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 234 113 126 33 74 = [282, 393] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2523 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 484 → positive (val t A B rest) [48, 159] := by
  intro hv
  have hr : Selector.realizes t B A 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 484) (rev := true) (d := 112) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 113 126 33 74 = [48, 159] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2530 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 483 → positive (val t A B rest) [239, 323, 349] := by
  intro hv
  have hr : Selector.realizes t A B 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 483) (rev := false) (d := 112) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 234 113 126 112 6 = [239, 323, 349] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2532 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 483 → positive (val t A B rest) [249, 286, 403] := by
  intro hv
  have hr : Selector.realizes t A B 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 483) (rev := false) (d := 112) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 234 113 126 112 10 = [249, 286, 403] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2533 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 484 → positive (val t A B rest) [15, 52, 169] := by
  intro hv
  have hr : Selector.realizes t B A 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 484) (rev := true) (d := 112) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 113 126 112 10 = [15, 52, 169] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2540 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 483 → positive (val t A B rest) [259, 333, 420] := by
  intro hv
  have hr : Selector.realizes t A B 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 483) (rev := false) (d := 112) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 234 113 126 17 104 = [259, 333, 420] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2552 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 483 → positive (val t A B rest) [275, 312, 376, 462] := by
  intro hv
  have hr : Selector.realizes t A B 112 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 483) (rev := false) (d := 112) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 234 113 126 112 2 = [275, 312, 376, 462] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2694 (agree : Realizes G t 35616) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [469, 471, 473, 475, 477, 479, 481, 483] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 112, ∀ j ∉ Joint.decode 112, Census.bit 35616 i j = true →
      (11 : Nat).testBit i.val ≠ (11 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 112) :=
    ⟨by decide,fun i => (11 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 112).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 112 →
      (univ \ Joint.decode 112).min' (by decide) ∈ J →
      ∃ i ∈ ([15, 13, 11, 9, 7, 5, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 469) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 469) (rev := false) (d := 112) (i := 15) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 15 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 471) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 471) (rev := false) (d := 112) (i := 13) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 13 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 473) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 473) (rev := false) (d := 112) (i := 11) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 475) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 475) (rev := false) (d := 112) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 477) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 477) (rev := false) (d := 112) (i := 7) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 479) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 479) (rev := false) (d := 112) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 481) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 481) (rev := false) (d := 112) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 483) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 483) (rev := false) (d := 112) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 112 1 from ⟨z,hi⟩)

theorem row2695 (agree : Realizes G t 35616) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [470, 472, 474, 476, 478, 480, 482, 484] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 112, ∀ j ∉ Joint.decode 112, Census.bit 35616 i j = true →
      (11 : Nat).testBit i.val ≠ (11 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 112) :=
    ⟨by decide,fun i => (11 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 112).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 112 →
      (univ \ Joint.decode 112).min' (by decide) ∈ J →
      ∃ i ∈ ([15, 13, 11, 9, 7, 5, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 470) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 470) (rev := true) (d := 112) (i := 15) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 15 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 472) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 472) (rev := true) (d := 112) (i := 13) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 13 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 474) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 474) (rev := true) (d := 112) (i := 11) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 476) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 476) (rev := true) (d := 112) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 478) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 478) (rev := true) (d := 112) (i := 7) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 480) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 480) (rev := true) (d := 112) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 482) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 482) (rev := true) (d := 112) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 484) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 484) (rev := true) (d := 112) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 112 1 from ⟨z,hi⟩)

theorem row2696 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 485 → positive (val t A B rest) [235] := by
  intro hv
  have hr : Selector.realizes t A B 104 23 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 485) (rev := false) (d := 104) (i := 23) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 104 7 104 = [235] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2697 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 486 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 104 23 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 486) (rev := true) (d := 104) (i := 23) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 104 7 104 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2698 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 485 → positive (val t A B rest) [259] := by
  intro hv
  have hr : Selector.realizes t A B 104 23 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 485) (rev := false) (d := 104) (i := 23) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 104 19 104 = [259] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2699 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 486 → positive (val t A B rest) [25] := by
  intro hv
  have hr : Selector.realizes t B A 104 23 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 486) (rev := true) (d := 104) (i := 23) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 104 19 104 = [25] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2700 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 485 → positive (val t A B rest) [270] := by
  intro hv
  have hr : Selector.realizes t A B 104 23 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 485) (rev := false) (d := 104) (i := 23) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 104 3 104 = [270] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2701 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 486 → positive (val t A B rest) [36] := by
  intro hv
  have hr : Selector.realizes t B A 104 23 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 486) (rev := true) (d := 104) (i := 23) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 104 3 104 = [36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2702 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 485 → positive (val t A B rest) [236, 237] := by
  intro hv
  have hr : Selector.realizes t A B 104 23 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 485) (rev := false) (d := 104) (i := 23) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 104 7 40 = [236, 237] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2703 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 486 → positive (val t A B rest) [2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 104 23 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 486) (rev := true) (d := 104) (i := 23) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 104 7 40 = [2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2705 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 486 → positive (val t A B rest) [4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 104 23 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 486) (rev := true) (d := 104) (i := 23) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 104 7 72 = [4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2706 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 485 → positive (val t A B rest) [239, 243] := by
  intro hv
  have hr : Selector.realizes t A B 104 23 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 485) (rev := false) (d := 104) (i := 23) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 104 7 96 = [239, 243] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2712 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 485 → positive (val t A B rest) [255, 263] := by
  intro hv
  have hr : Selector.realizes t A B 104 23 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 485) (rev := false) (d := 104) (i := 23) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 104 19 96 = [255, 263] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2718 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 485 → positive (val t A B rest) [333, 420] := by
  intro hv
  have hr : Selector.realizes t A B 104 23 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 485) (rev := false) (d := 104) (i := 23) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 104 17 104 = [333, 420] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2720 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 485 → positive (val t A B rest) [296, 437] := by
  intro hv
  have hr : Selector.realizes t A B 104 23 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 485) (rev := false) (d := 104) (i := 23) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 104 18 104 = [296, 437] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2722 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 485 → positive (val t A B rest) [245, 249, 253] := by
  intro hv
  have hr : Selector.realizes t A B 104 23 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 485) (rev := false) (d := 104) (i := 23) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 104 11 96 = [245, 249, 253] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2732 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 485 → positive (val t A B rest) [319, 332, 343] := by
  intro hv
  have hr : Selector.realizes t A B 104 23 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 485) (rev := false) (d := 104) (i := 23) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 104 70 40 = [319, 332, 343] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2738 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 485 → positive (val t A B rest) [307, 420, 456] := by
  intro hv
  have hr : Selector.realizes t A B 104 23 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 485) (rev := false) (d := 104) (i := 23) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 104 2 104 = [307, 420, 456] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2852 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 487 → positive (val t A B rest) [282] := by
  intro hv
  have hr : Selector.realizes t A B 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 487) (rev := false) (d := 104) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 234 125 106 37 74 = [282] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2853 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 488 → positive (val t A B rest) [48] := by
  intro hv
  have hr : Selector.realizes t B A 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 488) (rev := true) (d := 104) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 106 37 74 = [48] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2854 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 487 → positive (val t A B rest) [383] := by
  intro hv
  have hr : Selector.realizes t A B 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 487) (rev := false) (d := 104) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 234 125 106 49 74 = [383] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2856 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 487 → positive (val t A B rest) [393] := by
  intro hv
  have hr : Selector.realizes t A B 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 487) (rev := false) (d := 104) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 234 125 106 33 74 = [393] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2859 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 488 → positive (val t A B rest) [49, 50] := by
  intro hv
  have hr : Selector.realizes t B A 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 488) (rev := true) (d := 104) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 106 37 10 = [49, 50] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2865 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 488 → positive (val t A B rest) [59, 69] := by
  intro hv
  have hr : Selector.realizes t B A 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 488) (rev := true) (d := 104) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 106 37 72 = [59, 69] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2874 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 487 → positive (val t A B rest) [329, 410] := by
  intro hv
  have hr : Selector.realizes t A B 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 487) (rev := false) (d := 104) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 234 125 106 49 66 = [329, 410] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2875 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 488 → positive (val t A B rest) [95, 176] := by
  intro hv
  have hr : Selector.realizes t B A 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 488) (rev := true) (d := 104) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 106 49 66 = [95, 176] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2879 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 488 → positive (val t A B rest) [1, 62, 73] := by
  intro hv
  have hr : Selector.realizes t B A 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 488) (rev := true) (d := 104) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 106 5 104 = [1, 62, 73] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2880 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 487 → positive (val t A B rest) [319, 356, 366] := by
  intro hv
  have hr : Selector.realizes t A B 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 487) (rev := false) (d := 104) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 234 125 106 41 66 = [319, 356, 366] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row2881 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 488 → positive (val t A B rest) [85, 122, 132] := by
  intro hv
  have hr : Selector.realizes t B A 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 488) (rev := true) (d := 104) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 106 41 66 = [85, 122, 132] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2885 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 488 → positive (val t A B rest) [11, 153, 164] := by
  intro hv
  have hr : Selector.realizes t B A 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 488) (rev := true) (d := 104) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 106 100 10 = [11, 153, 164] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2893 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 488 → positive (val t A B rest) [25, 99, 186] := by
  intro hv
  have hr : Selector.realizes t B A 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 488) (rev := true) (d := 104) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 106 17 104 = [25, 99, 186] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row2900 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 487 → positive (val t A B rest) [270, 344, 437, 456] := by
  intro hv
  have hr : Selector.realizes t A B 104 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 487) (rev := false) (d := 104) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 234 125 106 1 104 = [270, 344, 437, 456] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3042 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 489 → positive (val t A B rest) [245] := by
  intro hv
  have hr : Selector.realizes t A B 104 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 489) (rev := false) (d := 104) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 234 123 108 11 100 = [245] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3043 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 490 → positive (val t A B rest) [11] := by
  intro hv
  have hr : Selector.realizes t B A 104 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 490) (rev := true) (d := 104) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 108 11 100 = [11] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3044 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 489 → positive (val t A B rest) [255] := by
  intro hv
  have hr : Selector.realizes t A B 104 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 489) (rev := false) (d := 104) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 234 123 108 19 100 = [255] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3045 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 490 → positive (val t A B rest) [21] := by
  intro hv
  have hr : Selector.realizes t B A 104 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 490) (rev := true) (d := 104) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 108 19 100 = [21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3047 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 490 → positive (val t A B rest) [25] := by
  intro hv
  have hr : Selector.realizes t B A 104 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 490) (rev := true) (d := 104) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 108 19 104 = [25] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3050 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 489 → positive (val t A B rest) [265] := by
  intro hv
  have hr : Selector.realizes t A B 104 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 489) (rev := false) (d := 104) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 234 123 108 3 100 = [265] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3051 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 490 → positive (val t A B rest) [31] := by
  intro hv
  have hr : Selector.realizes t B A 104 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 490) (rev := true) (d := 104) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 108 3 100 = [31] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3056 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 489 → positive (val t A B rest) [249, 253] := by
  intro hv
  have hr : Selector.realizes t A B 104 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 489) (rev := false) (d := 104) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 234 123 108 11 96 = [249, 253] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3066 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 489 → positive (val t A B rest) [235, 270] := by
  intro hv
  have hr : Selector.realizes t A B 104 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 489) (rev := false) (d := 104) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 234 123 108 3 104 = [235, 270] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3068 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 489 → positive (val t A B rest) [360, 371] := by
  intro hv
  have hr : Selector.realizes t A B 104 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 489) (rev := false) (d := 104) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 234 123 108 9 100 = [360, 371] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3069 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 490 → positive (val t A B rest) [126, 137] := by
  intro hv
  have hr : Selector.realizes t B A 104 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 490) (rev := true) (d := 104) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 108 9 100 = [126, 137] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3070 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 489 → positive (val t A B rest) [387, 398] := by
  intro hv
  have hr : Selector.realizes t A B 104 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 489) (rev := false) (d := 104) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 234 123 108 10 100 = [387, 398] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3072 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 489 → positive (val t A B rest) [387, 415] := by
  intro hv
  have hr : Selector.realizes t A B 104 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 489) (rev := false) (d := 104) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 234 123 108 17 100 = [387, 415] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3076 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 489 → positive (val t A B rest) [360, 432] := by
  intro hv
  have hr : Selector.realizes t A B 104 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 489) (rev := false) (d := 104) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 234 123 108 18 100 = [360, 432] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3077 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 490 → positive (val t A B rest) [126, 198] := by
  intro hv
  have hr : Selector.realizes t B A 104 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 490) (rev := true) (d := 104) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 108 18 100 = [126, 198] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3078 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 489 → positive (val t A B rest) [296, 437] := by
  intro hv
  have hr : Selector.realizes t A B 104 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 489) (rev := false) (d := 104) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 234 123 108 18 104 = [296, 437] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3088 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 489 → positive (val t A B rest) [319, 357, 367] := by
  intro hv
  have hr : Selector.realizes t A B 104 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 489) (rev := false) (d := 104) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 234 123 108 41 68 = [319, 357, 367] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3104 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 489 → positive (val t A B rest) [371, 415, 450] := by
  intro hv
  have hr : Selector.realizes t A B 104 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 489) (rev := false) (d := 104) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 234 123 108 2 100 = [371, 415, 450] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3107 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 490 → positive (val t A B rest) [164, 198, 216] := by
  intro hv
  have hr : Selector.realizes t B A 104 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 490) (rev := true) (d := 104) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 108 1 100 = [164, 198, 216] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3260 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 491 → positive (val t A B rest) [319] := by
  intro hv
  have hr : Selector.realizes t A B 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 491) (rev := false) (d := 104) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 234 121 110 41 70 = [319] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3261 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 492 → positive (val t A B rest) [85] := by
  intro hv
  have hr : Selector.realizes t B A 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 492) (rev := true) (d := 104) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 110 41 70 = [85] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3262 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 491 → positive (val t A B rest) [329] := by
  intro hv
  have hr : Selector.realizes t A B 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 491) (rev := false) (d := 104) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 234 121 110 49 70 = [329] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3263 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 492 → positive (val t A B rest) [95] := by
  intro hv
  have hr : Selector.realizes t B A 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 492) (rev := true) (d := 104) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 110 49 70 = [95] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3265 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 492 → positive (val t A B rest) [105] := by
  intro hv
  have hr : Selector.realizes t B A 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 492) (rev := true) (d := 104) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 110 33 70 = [105] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3266 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 491 → positive (val t A B rest) [383] := by
  intro hv
  have hr : Selector.realizes t A B 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 491) (rev := false) (d := 104) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 234 121 110 49 74 = [383] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3267 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 492 → positive (val t A B rest) [149] := by
  intro hv
  have hr : Selector.realizes t B A 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 492) (rev := true) (d := 104) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 110 49 74 = [149] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3268 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 491 → positive (val t A B rest) [410] := by
  intro hv
  have hr : Selector.realizes t A B 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 491) (rev := false) (d := 104) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 234 121 110 49 66 = [410] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3269 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 492 → positive (val t A B rest) [176] := by
  intro hv
  have hr : Selector.realizes t B A 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 492) (rev := true) (d := 104) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 110 49 66 = [176] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3273 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 492 → positive (val t A B rest) [88, 91] := by
  intro hv
  have hr : Selector.realizes t B A 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 492) (rev := true) (d := 104) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 110 9 70 = [88, 91] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3277 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 492 → positive (val t A B rest) [98, 101] := by
  intro hv
  have hr : Selector.realizes t B A 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 492) (rev := true) (d := 104) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 110 17 70 = [98, 101] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3279 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 492 → positive (val t A B rest) [98, 109] := by
  intro hv
  have hr : Selector.realizes t B A 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 492) (rev := true) (d := 104) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 110 40 70 = [98, 109] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3281 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 492 → positive (val t A B rest) [88, 113] := by
  intro hv
  have hr : Selector.realizes t B A 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 492) (rev := true) (d := 104) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 110 48 70 = [88, 113] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3283 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 492 → positive (val t A B rest) [122, 132] := by
  intro hv
  have hr : Selector.realizes t B A 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 492) (rev := true) (d := 104) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 110 41 66 = [122, 132] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3285 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 492 → positive (val t A B rest) [123, 133] := by
  intro hv
  have hr : Selector.realizes t B A 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 492) (rev := true) (d := 104) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 110 41 68 = [123, 133] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3290 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 491 → positive (val t A B rest) [282, 393] := by
  intro hv
  have hr : Selector.realizes t A B 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 491) (rev := false) (d := 104) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 234 121 110 33 74 = [282, 393] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3291 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 492 → positive (val t A B rest) [48, 159] := by
  intro hv
  have hr : Selector.realizes t B A 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 492) (rev := true) (d := 104) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 110 33 74 = [48, 159] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3300 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 491 → positive (val t A B rest) [235, 333, 344] := by
  intro hv
  have hr : Selector.realizes t A B 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 491) (rev := false) (d := 104) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 234 121 110 104 6 = [235, 333, 344] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3301 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 492 → positive (val t A B rest) [1, 99, 110] := by
  intro hv
  have hr : Selector.realizes t B A 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 492) (rev := true) (d := 104) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 110 104 6 = [1, 99, 110] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3302 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 491 → positive (val t A B rest) [239, 323, 349] := by
  intro hv
  have hr : Selector.realizes t A B 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 491) (rev := false) (d := 104) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 234 121 110 112 6 = [239, 323, 349] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3305 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 492 → positive (val t A B rest) [91, 101, 117] := by
  intro hv
  have hr : Selector.realizes t B A 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 492) (rev := true) (d := 104) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 110 32 70 = [91, 101, 117] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3307 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 492 → positive (val t A B rest) [109, 113, 117] := by
  intro hv
  have hr : Selector.realizes t B A 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 492) (rev := true) (d := 104) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 110 1 70 = [109, 113, 117] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3311 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 492 → positive (val t A B rest) [15, 52, 169] := by
  intro hv
  have hr : Selector.realizes t B A 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 492) (rev := true) (d := 104) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 110 112 10 = [15, 52, 169] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3317 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 492 → positive (val t A B rest) [21, 153, 181] := by
  intro hv
  have hr : Selector.realizes t B A 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 492) (rev := true) (d := 104) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 110 17 100 = [21, 153, 181] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3319 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 492 → positive (val t A B rest) [25, 99, 186] := by
  intro hv
  have hr : Selector.realizes t B A 104 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 492) (rev := true) (d := 104) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 121 110 17 104 = [25, 99, 186] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3496 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 493 → positive (val t A B rest) [235] := by
  intro hv
  have hr : Selector.realizes t A B 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 493) (rev := false) (d := 104) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 234 111 120 7 104 = [235] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3497 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 494 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 494) (rev := true) (d := 104) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 120 7 104 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3498 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 493 → positive (val t A B rest) [239] := by
  intro hv
  have hr : Selector.realizes t A B 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 493) (rev := false) (d := 104) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 234 111 120 7 112 = [239] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3499 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 494 → positive (val t A B rest) [5] := by
  intro hv
  have hr : Selector.realizes t B A 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 494) (rev := true) (d := 104) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 120 7 112 = [5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3500 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 493 → positive (val t A B rest) [243] := by
  intro hv
  have hr : Selector.realizes t A B 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 493) (rev := false) (d := 104) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 234 111 120 7 96 = [243] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3502 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 493 → positive (val t A B rest) [249] := by
  intro hv
  have hr : Selector.realizes t A B 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 493) (rev := false) (d := 104) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 234 111 120 11 112 = [249] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3504 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 493 → positive (val t A B rest) [275] := by
  intro hv
  have hr : Selector.realizes t A B 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 493) (rev := false) (d := 104) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 234 111 120 3 112 = [275] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3518 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 493 → positive (val t A B rest) [245, 253] := by
  intro hv
  have hr : Selector.realizes t A B 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 493) (rev := false) (d := 104) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 234 111 120 11 96 = [245, 253] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3526 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 493 → positive (val t A B rest) [333, 344] := by
  intro hv
  have hr : Selector.realizes t A B 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 493) (rev := false) (d := 104) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 234 111 120 6 104 = [333, 344] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3528 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 493 → positive (val t A B rest) [323, 349] := by
  intro hv
  have hr : Selector.realizes t A B 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 493) (rev := false) (d := 104) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 234 111 120 6 112 = [323, 349] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3530 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 493 → positive (val t A B rest) [323, 376] := by
  intro hv
  have hr : Selector.realizes t A B 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 493) (rev := false) (d := 104) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 234 111 120 9 112 = [323, 376] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3532 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 493 → positive (val t A B rest) [286, 403] := by
  intro hv
  have hr : Selector.realizes t A B 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 493) (rev := false) (d := 104) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 234 111 120 10 112 = [286, 403] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3548 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 493 → positive (val t A B rest) [319, 332, 343] := by
  intro hv
  have hr : Selector.realizes t A B 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 493) (rev := false) (d := 104) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 234 111 120 70 40 = [319, 332, 343] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3554 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 493 → positive (val t A B rest) [320, 356, 368] := by
  intro hv
  have hr : Selector.realizes t A B 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 493) (rev := false) (d := 104) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 234 111 120 41 80 = [320, 356, 368] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3557 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 494 → positive (val t A B rest) [51, 149, 167] := by
  intro hv
  have hr : Selector.realizes t B A 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 494) (rev := true) (d := 104) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 120 74 48 = [51, 149, 167] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3566 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 493 → positive (val t A B rest) [325, 335, 339, 351] := by
  intro hv
  have hr : Selector.realizes t A B 104 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 493) (rev := false) (d := 104) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 234 111 120 70 32 = [325, 335, 339, 351] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3714 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 495 → positive (val t A B rest) [282] := by
  intro hv
  have hr : Selector.realizes t A B 104 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 495) (rev := false) (d := 104) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 234 109 122 37 74 = [282] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3715 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 496 → positive (val t A B rest) [48] := by
  intro hv
  have hr : Selector.realizes t B A 104 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 496) (rev := true) (d := 104) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 122 37 74 = [48] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3716 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 495 → positive (val t A B rest) [292] := by
  intro hv
  have hr : Selector.realizes t A B 104 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 495) (rev := false) (d := 104) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 234 109 122 37 82 = [292] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3717 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 496 → positive (val t A B rest) [58] := by
  intro hv
  have hr : Selector.realizes t B A 104 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 496) (rev := true) (d := 104) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 122 37 82 = [58] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3720 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 495 → positive (val t A B rest) [356] := by
  intro hv
  have hr : Selector.realizes t A B 104 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 495) (rev := false) (d := 104) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 234 109 122 41 82 = [356] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3721 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 496 → positive (val t A B rest) [122] := by
  intro hv
  have hr : Selector.realizes t B A 104 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 496) (rev := true) (d := 104) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 122 41 82 = [122] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3722 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 495 → positive (val t A B rest) [427] := by
  intro hv
  have hr : Selector.realizes t A B 104 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 495) (rev := false) (d := 104) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 234 109 122 33 82 = [427] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3725 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 496 → positive (val t A B rest) [49, 50] := by
  intro hv
  have hr : Selector.realizes t B A 104 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 496) (rev := true) (d := 104) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 122 37 10 = [49, 50] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3735 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 496 → positive (val t A B rest) [49, 70] := by
  intro hv
  have hr : Selector.realizes t B A 104 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 496) (rev := true) (d := 104) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 122 37 80 = [49, 70] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3740 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 495 → positive (val t A B rest) [319, 366] := by
  intro hv
  have hr : Selector.realizes t A B 104 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 495) (rev := false) (d := 104) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 234 109 122 41 66 = [319, 366] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3741 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 496 → positive (val t A B rest) [85, 132] := by
  intro hv
  have hr : Selector.realizes t B A 104 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 496) (rev := true) (d := 104) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 122 41 66 = [85, 132] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3743 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 496 → positive (val t A B rest) [86, 134] := by
  intro hv
  have hr : Selector.realizes t B A 104 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 496) (rev := true) (d := 104) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 122 41 80 = [86, 134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3745 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 496 → positive (val t A B rest) [149, 159] := by
  intro hv
  have hr : Selector.realizes t B A 104 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 496) (rev := true) (d := 104) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 122 33 74 = [149, 159] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3762 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 495 → positive (val t A B rest) [249, 323, 376] := by
  intro hv
  have hr : Selector.realizes t A B 104 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 495) (rev := false) (d := 104) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 234 109 122 9 112 = [249, 323, 376] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3765 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 496 → positive (val t A B rest) [11, 153, 164] := by
  intro hv
  have hr : Selector.realizes t B A 104 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 496) (rev := true) (d := 104) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 122 100 10 = [11, 153, 164] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3770 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 495 → positive (val t A B rest) [259, 296, 437] := by
  intro hv
  have hr : Selector.realizes t A B 104 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 495) (rev := false) (d := 104) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 234 109 122 104 18 = [259, 296, 437] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3950 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 497 → positive (val t A B rest) [245] := by
  intro hv
  have hr : Selector.realizes t A B 104 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 497) (rev := false) (d := 104) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 234 107 124 11 100 = [245] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3951 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 498 → positive (val t A B rest) [11] := by
  intro hv
  have hr : Selector.realizes t B A 104 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 498) (rev := true) (d := 104) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 124 11 100 = [11] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3952 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 497 → positive (val t A B rest) [249] := by
  intro hv
  have hr : Selector.realizes t A B 104 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 497) (rev := false) (d := 104) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 234 107 124 11 112 = [249] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3955 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 498 → positive (val t A B rest) [19] := by
  intro hv
  have hr : Selector.realizes t B A 104 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 498) (rev := true) (d := 104) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 124 11 96 = [19] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3964 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 497 → positive (val t A B rest) [255, 265] := by
  intro hv
  have hr : Selector.realizes t A B 104 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 497) (rev := false) (d := 104) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 234 107 124 3 100 = [255, 265] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3966 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 497 → positive (val t A B rest) [239, 275] := by
  intro hv
  have hr : Selector.realizes t A B 104 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 497) (rev := false) (d := 104) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 234 107 124 3 112 = [239, 275] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3967 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 498 → positive (val t A B rest) [5, 41] := by
  intro hv
  have hr : Selector.realizes t B A 104 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 498) (rev := true) (d := 104) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 124 3 112 = [5, 41] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row3970 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 497 → positive (val t A B rest) [323, 376] := by
  intro hv
  have hr : Selector.realizes t A B 104 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 497) (rev := false) (d := 104) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 234 107 124 9 112 = [323, 376] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3972 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 497 → positive (val t A B rest) [387, 398] := by
  intro hv
  have hr : Selector.realizes t A B 104 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 497) (rev := false) (d := 104) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 234 107 124 10 100 = [387, 398] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3974 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 497 → positive (val t A B rest) [286, 403] := by
  intro hv
  have hr : Selector.realizes t A B 104 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 497) (rev := false) (d := 104) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 234 107 124 10 112 = [286, 403] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3980 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 497 → positive (val t A B rest) [235, 259, 270] := by
  intro hv
  have hr : Selector.realizes t A B 104 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 497) (rev := false) (d := 104) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 234 107 124 3 104 = [235, 259, 270] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3984 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 497 → positive (val t A B rest) [319, 357, 367] := by
  intro hv
  have hr : Selector.realizes t A B 104 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 497) (rev := false) (d := 104) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 234 107 124 41 68 = [319, 357, 367] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row3993 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 498 → positive (val t A B rest) [51, 149, 167] := by
  intro hv
  have hr : Selector.realizes t B A 104 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 498) (rev := true) (d := 104) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 124 74 48 = [51, 149, 167] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4142 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 499 → positive (val t A B rest) [319] := by
  intro hv
  have hr : Selector.realizes t A B 104 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 499) (rev := false) (d := 104) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 234 105 126 41 70 = [319] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4143 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 500 → positive (val t A B rest) [85] := by
  intro hv
  have hr : Selector.realizes t B A 104 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 500) (rev := true) (d := 104) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 105 126 41 70 = [85] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4144 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 499 → positive (val t A B rest) [356] := by
  intro hv
  have hr : Selector.realizes t A B 104 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 499) (rev := false) (d := 104) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 234 105 126 41 82 = [356] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4145 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 500 → positive (val t A B rest) [122] := by
  intro hv
  have hr : Selector.realizes t B A 104 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 500) (rev := true) (d := 104) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 105 126 41 82 = [122] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4146 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 499 → positive (val t A B rest) [366] := by
  intro hv
  have hr : Selector.realizes t A B 104 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 499) (rev := false) (d := 104) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 234 105 126 41 66 = [366] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4147 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 500 → positive (val t A B rest) [132] := by
  intro hv
  have hr : Selector.realizes t B A 104 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 500) (rev := true) (d := 104) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 105 126 41 66 = [132] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4154 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 499 → positive (val t A B rest) [332, 343] := by
  intro hv
  have hr : Selector.realizes t A B 104 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 499) (rev := false) (d := 104) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 234 105 126 40 70 = [332, 343] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4157 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 500 → positive (val t A B rest) [123, 124] := by
  intro hv
  have hr : Selector.realizes t B A 104 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 500) (rev := true) (d := 104) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 105 126 41 18 = [123, 124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4161 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 500 → positive (val t A B rest) [123, 133] := by
  intro hv
  have hr : Selector.realizes t B A 104 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 500) (rev := true) (d := 104) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 105 126 41 68 = [123, 133] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4163 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 500 → positive (val t A B rest) [86, 134] := by
  intro hv
  have hr : Selector.realizes t B A 104 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 500) (rev := true) (d := 104) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 105 126 41 80 = [86, 134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4164 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 499 → positive (val t A B rest) [292, 427] := by
  intro hv
  have hr : Selector.realizes t A B 104 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 499) (rev := false) (d := 104) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 234 105 126 33 82 = [292, 427] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4165 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 500 → positive (val t A B rest) [58, 193] := by
  intro hv
  have hr : Selector.realizes t B A 104 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 500) (rev := true) (d := 104) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 105 126 33 82 = [58, 193] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4173 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 500 → positive (val t A B rest) [133, 134, 135] := by
  intro hv
  have hr : Selector.realizes t B A 104 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 500) (rev := true) (d := 104) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 105 126 41 2 = [133, 134, 135] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4175 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 500 → positive (val t A B rest) [11, 126, 137] := by
  intro hv
  have hr : Selector.realizes t B A 104 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 500) (rev := true) (d := 104) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 105 126 9 100 = [11, 126, 137] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4176 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 499 → positive (val t A B rest) [249, 323, 376] := by
  intro hv
  have hr : Selector.realizes t A B 104 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 499) (rev := false) (d := 104) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 234 105 126 9 112 = [249, 323, 376] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4180 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 499 → positive (val t A B rest) [282, 383, 393] := by
  intro hv
  have hr : Selector.realizes t A B 104 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 499) (rev := false) (d := 104) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 234 105 126 33 74 = [282, 383, 393] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4181 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 500 → positive (val t A B rest) [48, 149, 159] := by
  intro hv
  have hr : Selector.realizes t B A 104 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 500) (rev := true) (d := 104) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 105 126 33 74 = [48, 149, 159] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4182 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 499 → positive (val t A B rest) [259, 296, 437] := by
  intro hv
  have hr : Selector.realizes t A B 104 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 499) (rev := false) (d := 104) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 234 105 126 104 18 = [259, 296, 437] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4332 (agree : Realizes G t 35616) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [485, 487, 489, 491, 493, 495, 497, 499] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 104, ∀ j ∉ Joint.decode 104, Census.bit 35616 i j = true →
      (19 : Nat).testBit i.val ≠ (19 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 104) :=
    ⟨by decide,fun i => (19 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 104).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 104 →
      (univ \ Joint.decode 104).min' (by decide) ∈ J →
      ∃ i ∈ ([23, 21, 19, 17, 7, 5, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 485) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 485) (rev := false) (d := 104) (i := 23) (by decide) rfl).mpr
      (show Selector.realizes t A B 104 23 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 487) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 487) (rev := false) (d := 104) (i := 21) (by decide) rfl).mpr
      (show Selector.realizes t A B 104 21 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 489) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 489) (rev := false) (d := 104) (i := 19) (by decide) rfl).mpr
      (show Selector.realizes t A B 104 19 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 491) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 491) (rev := false) (d := 104) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t A B 104 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 493) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 493) (rev := false) (d := 104) (i := 7) (by decide) rfl).mpr
      (show Selector.realizes t A B 104 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 495) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 495) (rev := false) (d := 104) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t A B 104 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 497) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 497) (rev := false) (d := 104) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t A B 104 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 499) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 499) (rev := false) (d := 104) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 104 1 from ⟨z,hi⟩)

theorem row4333 (agree : Realizes G t 35616) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [486, 488, 490, 492, 494, 496, 498, 500] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 104, ∀ j ∉ Joint.decode 104, Census.bit 35616 i j = true →
      (19 : Nat).testBit i.val ≠ (19 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 104) :=
    ⟨by decide,fun i => (19 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 104).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 104 →
      (univ \ Joint.decode 104).min' (by decide) ∈ J →
      ∃ i ∈ ([23, 21, 19, 17, 7, 5, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 486) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 486) (rev := true) (d := 104) (i := 23) (by decide) rfl).mpr
      (show Selector.realizes t B A 104 23 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 488) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 488) (rev := true) (d := 104) (i := 21) (by decide) rfl).mpr
      (show Selector.realizes t B A 104 21 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 490) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 490) (rev := true) (d := 104) (i := 19) (by decide) rfl).mpr
      (show Selector.realizes t B A 104 19 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 492) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 492) (rev := true) (d := 104) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t B A 104 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 494) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 494) (rev := true) (d := 104) (i := 7) (by decide) rfl).mpr
      (show Selector.realizes t B A 104 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 496) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 496) (rev := true) (d := 104) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t B A 104 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 498) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 498) (rev := true) (d := 104) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t B A 104 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 500) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 500) (rev := true) (d := 104) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 104 1 from ⟨z,hi⟩)

theorem row4334 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 501 → positive (val t A B rest) [245] := by
  intro hv
  have hr : Selector.realizes t A B 100 27 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 501) (rev := false) (d := 100) (i := 27) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 100 11 100 = [245] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4335 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 502 → positive (val t A B rest) [11] := by
  intro hv
  have hr : Selector.realizes t B A 100 27 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 502) (rev := true) (d := 100) (i := 27) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 100 11 100 = [11] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4336 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 501 → positive (val t A B rest) [255] := by
  intro hv
  have hr : Selector.realizes t A B 100 27 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 501) (rev := false) (d := 100) (i := 27) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 100 19 100 = [255] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4337 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 502 → positive (val t A B rest) [21] := by
  intro hv
  have hr : Selector.realizes t B A 100 27 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 502) (rev := true) (d := 100) (i := 27) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 100 19 100 = [21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4338 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 501 → positive (val t A B rest) [265] := by
  intro hv
  have hr : Selector.realizes t A B 100 27 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 501) (rev := false) (d := 100) (i := 27) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 100 3 100 = [265] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4339 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 502 → positive (val t A B rest) [31] := by
  intro hv
  have hr : Selector.realizes t B A 100 27 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 502) (rev := true) (d := 100) (i := 27) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 100 3 100 = [31] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4344 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 501 → positive (val t A B rest) [249, 253] := by
  intro hv
  have hr : Selector.realizes t A B 100 27 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 501) (rev := false) (d := 100) (i := 27) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 100 11 96 = [249, 253] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4350 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 501 → positive (val t A B rest) [259, 263] := by
  intro hv
  have hr : Selector.realizes t A B 100 27 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 501) (rev := false) (d := 100) (i := 27) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 100 19 96 = [259, 263] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4354 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 501 → positive (val t A B rest) [387, 398] := by
  intro hv
  have hr : Selector.realizes t A B 100 27 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 501) (rev := false) (d := 100) (i := 27) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 100 10 100 = [387, 398] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4355 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 502 → positive (val t A B rest) [153, 164] := by
  intro hv
  have hr : Selector.realizes t B A 100 27 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 502) (rev := true) (d := 100) (i := 27) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 100 10 100 = [153, 164] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4356 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 501 → positive (val t A B rest) [387, 415] := by
  intro hv
  have hr : Selector.realizes t A B 100 27 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 501) (rev := false) (d := 100) (i := 27) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 100 17 100 = [387, 415] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4357 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 502 → positive (val t A B rest) [153, 181] := by
  intro hv
  have hr : Selector.realizes t B A 100 27 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 502) (rev := true) (d := 100) (i := 27) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 100 17 100 = [153, 181] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4368 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 501 → positive (val t A B rest) [319, 357, 367] := by
  intro hv
  have hr : Selector.realizes t A B 100 27 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 501) (rev := false) (d := 100) (i := 27) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 100 41 68 = [319, 357, 367] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4372 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 501 → positive (val t A B rest) [329, 384, 411] := by
  intro hv
  have hr : Selector.realizes t A B 100 27 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 501) (rev := false) (d := 100) (i := 27) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 100 49 68 = [329, 384, 411] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4376 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 501 → positive (val t A B rest) [371, 415, 450] := by
  intro hv
  have hr : Selector.realizes t A B 100 27 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 501) (rev := false) (d := 100) (i := 27) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 100 2 100 = [371, 415, 450] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4377 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 502 → positive (val t A B rest) [137, 181, 216] := by
  intro hv
  have hr : Selector.realizes t B A 100 27 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 502) (rev := true) (d := 100) (i := 27) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 100 2 100 = [137, 181, 216] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4379 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 502 → positive (val t A B rest) [164, 198, 216] := by
  intro hv
  have hr : Selector.realizes t B A 100 27 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 502) (rev := true) (d := 100) (i := 27) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 100 1 100 = [164, 198, 216] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4490 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 503 → positive (val t A B rest) [319] := by
  intro hv
  have hr : Selector.realizes t A B 100 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 503) (rev := false) (d := 100) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 234 125 102 41 70 = [319] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4491 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 504 → positive (val t A B rest) [85] := by
  intro hv
  have hr : Selector.realizes t B A 100 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 504) (rev := true) (d := 100) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 102 41 70 = [85] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4492 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 503 → positive (val t A B rest) [329] := by
  intro hv
  have hr : Selector.realizes t A B 100 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 503) (rev := false) (d := 100) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 234 125 102 49 70 = [329] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4493 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 504 → positive (val t A B rest) [95] := by
  intro hv
  have hr : Selector.realizes t B A 100 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 504) (rev := true) (d := 100) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 102 49 70 = [95] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4494 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 503 → positive (val t A B rest) [339] := by
  intro hv
  have hr : Selector.realizes t A B 100 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 503) (rev := false) (d := 100) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 234 125 102 33 70 = [339] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4495 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 504 → positive (val t A B rest) [105] := by
  intro hv
  have hr : Selector.realizes t B A 100 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 504) (rev := true) (d := 100) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 102 33 70 = [105] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4499 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 504 → positive (val t A B rest) [88, 91] := by
  intro hv
  have hr : Selector.realizes t B A 100 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 504) (rev := true) (d := 100) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 102 9 70 = [88, 91] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4502 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 503 → positive (val t A B rest) [332, 335] := by
  intro hv
  have hr : Selector.realizes t A B 100 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 503) (rev := false) (d := 100) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 234 125 102 17 70 = [332, 335] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4503 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 504 → positive (val t A B rest) [98, 101] := by
  intro hv
  have hr : Selector.realizes t B A 100 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 504) (rev := true) (d := 100) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 102 17 70 = [98, 101] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4504 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 503 → positive (val t A B rest) [332, 343] := by
  intro hv
  have hr : Selector.realizes t A B 100 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 503) (rev := false) (d := 100) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 234 125 102 40 70 = [332, 343] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4505 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 504 → positive (val t A B rest) [98, 109] := by
  intro hv
  have hr : Selector.realizes t B A 100 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 504) (rev := true) (d := 100) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 102 40 70 = [98, 109] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4507 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 504 → positive (val t A B rest) [88, 113] := by
  intro hv
  have hr : Selector.realizes t B A 100 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 504) (rev := true) (d := 100) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 102 48 70 = [88, 113] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4509 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 504 → positive (val t A B rest) [122, 132] := by
  intro hv
  have hr : Selector.realizes t B A 100 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 504) (rev := true) (d := 100) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 102 41 66 = [122, 132] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4511 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 504 → positive (val t A B rest) [123, 133] := by
  intro hv
  have hr : Selector.realizes t B A 100 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 504) (rev := true) (d := 100) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 102 41 68 = [123, 133] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4513 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 504 → positive (val t A B rest) [149, 176] := by
  intro hv
  have hr : Selector.realizes t B A 100 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 504) (rev := true) (d := 100) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 102 49 66 = [149, 176] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4517 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 504 → positive (val t A B rest) [48, 58, 68] := by
  intro hv
  have hr : Selector.realizes t B A 100 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 504) (rev := true) (d := 100) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 102 37 66 = [48, 58, 68] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4522 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 503 → positive (val t A B rest) [239, 323, 349] := by
  intro hv
  have hr : Selector.realizes t A B 100 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 503) (rev := false) (d := 100) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 234 125 102 112 6 = [239, 323, 349] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4523 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 504 → positive (val t A B rest) [5, 89, 115] := by
  intro hv
  have hr : Selector.realizes t B A 100 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 504) (rev := true) (d := 100) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 102 112 6 = [5, 89, 115] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4525 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 504 → positive (val t A B rest) [91, 101, 117] := by
  intro hv
  have hr : Selector.realizes t B A 100 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 504) (rev := true) (d := 100) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 102 32 70 = [91, 101, 117] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4527 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 504 → positive (val t A B rest) [109, 113, 117] := by
  intro hv
  have hr : Selector.realizes t B A 100 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 504) (rev := true) (d := 100) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 102 1 70 = [109, 113, 117] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4528 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 503 → positive (val t A B rest) [245, 360, 371] := by
  intro hv
  have hr : Selector.realizes t A B 100 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 503) (rev := false) (d := 100) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 234 125 102 9 100 = [245, 360, 371] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4529 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 504 → positive (val t A B rest) [11, 126, 137] := by
  intro hv
  have hr : Selector.realizes t B A 100 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 504) (rev := true) (d := 100) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 102 9 100 = [11, 126, 137] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4530 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 503 → positive (val t A B rest) [255, 387, 415] := by
  intro hv
  have hr : Selector.realizes t A B 100 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 503) (rev := false) (d := 100) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 234 125 102 17 100 = [255, 387, 415] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4531 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 504 → positive (val t A B rest) [21, 153, 181] := by
  intro hv
  have hr : Selector.realizes t B A 100 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 504) (rev := true) (d := 100) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 102 17 100 = [21, 153, 181] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4538 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 503 → positive (val t A B rest) [265, 398, 432, 450] := by
  intro hv
  have hr : Selector.realizes t A B 100 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 503) (rev := false) (d := 100) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 234 125 102 1 100 = [265, 398, 432, 450] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4539 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 504 → positive (val t A B rest) [31, 164, 198, 216] := by
  intro hv
  have hr : Selector.realizes t B A 100 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 504) (rev := true) (d := 100) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 0 125 102 1 100 = [31, 164, 198, 216] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4680 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 505 → positive (val t A B rest) [235] := by
  intro hv
  have hr : Selector.realizes t A B 100 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 505) (rev := false) (d := 100) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 234 119 108 7 104 = [235] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4681 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 506 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 100 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 506) (rev := true) (d := 100) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 108 7 104 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4682 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 505 → positive (val t A B rest) [255] := by
  intro hv
  have hr : Selector.realizes t A B 100 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 505) (rev := false) (d := 100) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 234 119 108 19 100 = [255] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4683 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 506 → positive (val t A B rest) [21] := by
  intro hv
  have hr : Selector.realizes t B A 100 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 506) (rev := true) (d := 100) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 108 19 100 = [21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4685 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 506 → positive (val t A B rest) [25] := by
  intro hv
  have hr : Selector.realizes t B A 100 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 506) (rev := true) (d := 100) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 108 19 104 = [25] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4687 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 506 → positive (val t A B rest) [29] := by
  intro hv
  have hr : Selector.realizes t B A 100 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 506) (rev := true) (d := 100) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 108 19 96 = [29] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4689 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 506 → positive (val t A B rest) [36] := by
  intro hv
  have hr : Selector.realizes t B A 100 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 506) (rev := true) (d := 100) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 108 3 104 = [36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4690 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 505 → positive (val t A B rest) [236, 237] := by
  intro hv
  have hr : Selector.realizes t A B 100 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 505) (rev := false) (d := 100) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 234 119 108 7 40 = [236, 237] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4691 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 506 → positive (val t A B rest) [2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 100 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 506) (rev := true) (d := 100) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 108 7 40 = [2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4693 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 506 → positive (val t A B rest) [4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 100 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 506) (rev := true) (d := 100) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 108 7 72 = [4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4694 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 505 → positive (val t A B rest) [239, 243] := by
  intro hv
  have hr : Selector.realizes t A B 100 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 505) (rev := false) (d := 100) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 234 119 108 7 96 = [239, 243] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4695 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 506 → positive (val t A B rest) [5, 9] := by
  intro hv
  have hr : Selector.realizes t B A 100 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 506) (rev := true) (d := 100) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 108 7 96 = [5, 9] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4704 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 505 → positive (val t A B rest) [245, 265] := by
  intro hv
  have hr : Selector.realizes t A B 100 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 505) (rev := false) (d := 100) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 234 119 108 3 100 = [245, 265] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4705 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 506 → positive (val t A B rest) [11, 31] := by
  intro hv
  have hr : Selector.realizes t B A 100 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 506) (rev := true) (d := 100) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 108 3 100 = [11, 31] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4707 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 506 → positive (val t A B rest) [62, 73] := by
  intro hv
  have hr : Selector.realizes t B A 100 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 506) (rev := true) (d := 100) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 108 5 104 = [62, 73] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4709 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 506 → positive (val t A B rest) [99, 110] := by
  intro hv
  have hr : Selector.realizes t B A 100 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 506) (rev := true) (d := 100) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 108 6 104 = [99, 110] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4710 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 505 → positive (val t A B rest) [387, 415] := by
  intro hv
  have hr : Selector.realizes t A B 100 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 505) (rev := false) (d := 100) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 234 119 108 17 100 = [387, 415] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4711 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 506 → positive (val t A B rest) [153, 181] := by
  intro hv
  have hr : Selector.realizes t B A 100 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 506) (rev := true) (d := 100) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 108 17 100 = [153, 181] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4713 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 506 → positive (val t A B rest) [99, 186] := by
  intro hv
  have hr : Selector.realizes t B A 100 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 506) (rev := true) (d := 100) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 108 17 104 = [99, 186] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4716 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 505 → positive (val t A B rest) [296, 437] := by
  intro hv
  have hr : Selector.realizes t A B 100 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 505) (rev := false) (d := 100) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 234 119 108 18 104 = [296, 437] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4717 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 506 → positive (val t A B rest) [62, 203] := by
  intro hv
  have hr : Selector.realizes t B A 100 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 506) (rev := true) (d := 100) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 108 18 104 = [62, 203] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4728 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 505 → positive (val t A B rest) [319, 332, 343] := by
  intro hv
  have hr : Selector.realizes t A B 100 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 505) (rev := false) (d := 100) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 234 119 108 70 40 = [319, 332, 343] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4729 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 506 → positive (val t A B rest) [85, 98, 109] := by
  intro hv
  have hr : Selector.realizes t B A 100 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 506) (rev := true) (d := 100) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 108 70 40 = [85, 98, 109] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4730 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 505 → positive (val t A B rest) [329, 384, 411] := by
  intro hv
  have hr : Selector.realizes t A B 100 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 505) (rev := false) (d := 100) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 234 119 108 49 68 = [329, 384, 411] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4743 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 506 → positive (val t A B rest) [73, 186, 222] := by
  intro hv
  have hr : Selector.realizes t B A 100 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 506) (rev := true) (d := 100) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 108 2 104 = [73, 186, 222] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4898 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 507 → positive (val t A B rest) [282] := by
  intro hv
  have hr : Selector.realizes t A B 100 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 507) (rev := false) (d := 100) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 234 117 110 37 74 = [282] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4899 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 508 → positive (val t A B rest) [48] := by
  intro hv
  have hr : Selector.realizes t B A 100 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 508) (rev := true) (d := 100) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 110 37 74 = [48] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4900 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 507 → positive (val t A B rest) [329] := by
  intro hv
  have hr : Selector.realizes t A B 100 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 507) (rev := false) (d := 100) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 234 117 110 49 70 = [329] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4901 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 508 → positive (val t A B rest) [95] := by
  intro hv
  have hr : Selector.realizes t B A 100 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 508) (rev := true) (d := 100) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 110 49 70 = [95] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4903 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 508 → positive (val t A B rest) [149] := by
  intro hv
  have hr : Selector.realizes t B A 100 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 508) (rev := true) (d := 100) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 110 49 74 = [149] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4905 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 508 → positive (val t A B rest) [159] := by
  intro hv
  have hr : Selector.realizes t B A 100 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 508) (rev := true) (d := 100) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 110 33 74 = [159] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4907 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 508 → positive (val t A B rest) [176] := by
  intro hv
  have hr : Selector.realizes t B A 100 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 508) (rev := true) (d := 100) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 110 49 66 = [176] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4912 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 507 → positive (val t A B rest) [292, 302] := by
  intro hv
  have hr : Selector.realizes t A B 100 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 507) (rev := false) (d := 100) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 234 117 110 37 66 = [292, 302] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4913 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 508 → positive (val t A B rest) [58, 68] := by
  intro hv
  have hr : Selector.realizes t B A 100 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 508) (rev := true) (d := 100) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 110 37 66 = [58, 68] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4919 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 508 → positive (val t A B rest) [98, 101] := by
  intro hv
  have hr : Selector.realizes t B A 100 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 508) (rev := true) (d := 100) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 110 17 70 = [98, 101] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4920 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 507 → positive (val t A B rest) [319, 339] := by
  intro hv
  have hr : Selector.realizes t A B 100 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 507) (rev := false) (d := 100) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 234 117 110 33 70 = [319, 339] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4921 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 508 → positive (val t A B rest) [85, 105] := by
  intro hv
  have hr : Selector.realizes t B A 100 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 508) (rev := true) (d := 100) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 110 33 70 = [85, 105] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4923 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 508 → positive (val t A B rest) [88, 113] := by
  intro hv
  have hr : Selector.realizes t B A 100 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 508) (rev := true) (d := 100) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 110 48 70 = [88, 113] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4925 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 508 → positive (val t A B rest) [150, 151] := by
  intro hv
  have hr : Selector.realizes t B A 100 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 508) (rev := true) (d := 100) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 110 49 10 = [150, 151] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4933 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 508 → positive (val t A B rest) [150, 177] := by
  intro hv
  have hr : Selector.realizes t B A 100 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 508) (rev := true) (d := 100) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 110 49 68 = [150, 177] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4936 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 507 → positive (val t A B rest) [235, 296, 307] := by
  intro hv
  have hr : Selector.realizes t A B 100 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 507) (rev := false) (d := 100) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 234 117 110 5 104 = [235, 296, 307] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4937 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 508 → positive (val t A B rest) [1, 62, 73] := by
  intro hv
  have hr : Selector.realizes t B A 100 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 508) (rev := true) (d := 100) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 110 5 104 = [1, 62, 73] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4938 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 507 → positive (val t A B rest) [239, 323, 349] := by
  intro hv
  have hr : Selector.realizes t A B 100 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 507) (rev := false) (d := 100) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 234 117 110 112 6 = [239, 323, 349] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4939 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 508 → positive (val t A B rest) [5, 89, 115] := by
  intro hv
  have hr : Selector.realizes t B A 100 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 508) (rev := true) (d := 100) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 110 112 6 = [5, 89, 115] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4942 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 507 → positive (val t A B rest) [245, 387, 398] := by
  intro hv
  have hr : Selector.realizes t A B 100 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 507) (rev := false) (d := 100) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 234 117 110 100 10 = [245, 387, 398] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4943 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 508 → positive (val t A B rest) [11, 153, 164] := by
  intro hv
  have hr : Selector.realizes t B A 100 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 508) (rev := true) (d := 100) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 110 100 10 = [11, 153, 164] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4945 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 508 → positive (val t A B rest) [15, 52, 169] := by
  intro hv
  have hr : Selector.realizes t B A 100 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 508) (rev := true) (d := 100) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 110 112 10 = [15, 52, 169] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4953 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 508 → positive (val t A B rest) [177, 178, 179] := by
  intro hv
  have hr : Selector.realizes t B A 100 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 508) (rev := true) (d := 100) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 110 49 2 = [177, 178, 179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4954 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 507 → positive (val t A B rest) [255, 387, 415] := by
  intro hv
  have hr : Selector.realizes t A B 100 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 507) (rev := false) (d := 100) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 234 117 110 17 100 = [255, 387, 415] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row4955 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 508 → positive (val t A B rest) [21, 153, 181] := by
  intro hv
  have hr : Selector.realizes t B A 100 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 508) (rev := true) (d := 100) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 110 17 100 = [21, 153, 181] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4957 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 508 → positive (val t A B rest) [25, 99, 186] := by
  intro hv
  have hr : Selector.realizes t B A 100 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 508) (rev := true) (d := 100) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 110 17 104 = [25, 99, 186] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row4971 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 508 → positive (val t A B rest) [36, 110, 203, 222] := by
  intro hv
  have hr : Selector.realizes t B A 100 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 508) (rev := true) (d := 100) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 117 110 1 104 = [36, 110, 203, 222] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5134 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 509 → positive (val t A B rest) [239] := by
  intro hv
  have hr : Selector.realizes t A B 100 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 509) (rev := false) (d := 100) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 234 111 116 7 112 = [239] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5135 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 510 → positive (val t A B rest) [5] := by
  intro hv
  have hr : Selector.realizes t B A 100 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 510) (rev := true) (d := 100) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 116 7 112 = [5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5136 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 509 → positive (val t A B rest) [245] := by
  intro hv
  have hr : Selector.realizes t A B 100 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 509) (rev := false) (d := 100) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 234 111 116 11 100 = [245] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5137 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 510 → positive (val t A B rest) [11] := by
  intro hv
  have hr : Selector.realizes t B A 100 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 510) (rev := true) (d := 100) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 116 11 100 = [11] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5138 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 509 → positive (val t A B rest) [249] := by
  intro hv
  have hr : Selector.realizes t A B 100 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 509) (rev := false) (d := 100) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 234 111 116 11 112 = [249] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5139 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 510 → positive (val t A B rest) [15] := by
  intro hv
  have hr : Selector.realizes t B A 100 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 510) (rev := true) (d := 100) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 116 11 112 = [15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5142 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 509 → positive (val t A B rest) [275] := by
  intro hv
  have hr : Selector.realizes t A B 100 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 509) (rev := false) (d := 100) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 234 111 116 3 112 = [275] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5143 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 510 → positive (val t A B rest) [41] := by
  intro hv
  have hr : Selector.realizes t B A 100 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 510) (rev := true) (d := 100) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 116 3 112 = [41] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5145 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 510 → positive (val t A B rest) [4, 6] := by
  intro hv
  have hr : Selector.realizes t B A 100 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 510) (rev := true) (d := 100) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 116 7 48 = [4, 6] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5147 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 510 → positive (val t A B rest) [2, 8] := by
  intro hv
  have hr : Selector.realizes t B A 100 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 510) (rev := true) (d := 100) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 116 7 80 = [2, 8] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5148 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 509 → positive (val t A B rest) [235, 243] := by
  intro hv
  have hr : Selector.realizes t A B 100 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 509) (rev := false) (d := 100) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 234 111 116 7 96 = [235, 243] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5149 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 510 → positive (val t A B rest) [1, 9] := by
  intro hv
  have hr : Selector.realizes t B A 100 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 510) (rev := true) (d := 100) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 116 7 96 = [1, 9] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5161 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 510 → positive (val t A B rest) [52, 78] := by
  intro hv
  have hr : Selector.realizes t B A 100 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 510) (rev := true) (d := 100) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 116 5 112 = [52, 78] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5162 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 509 → positive (val t A B rest) [323, 349] := by
  intro hv
  have hr : Selector.realizes t A B 100 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 509) (rev := false) (d := 100) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 234 111 116 6 112 = [323, 349] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5163 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 510 → positive (val t A B rest) [89, 115] := by
  intro hv
  have hr : Selector.realizes t B A 100 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 510) (rev := true) (d := 100) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 116 6 112 = [89, 115] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5166 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 509 → positive (val t A B rest) [323, 376] := by
  intro hv
  have hr : Selector.realizes t A B 100 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 509) (rev := false) (d := 100) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 234 111 116 9 112 = [323, 376] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5167 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 510 → positive (val t A B rest) [89, 142] := by
  intro hv
  have hr : Selector.realizes t B A 100 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 510) (rev := true) (d := 100) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 116 9 112 = [89, 142] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5169 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 510 → positive (val t A B rest) [153, 164] := by
  intro hv
  have hr : Selector.realizes t B A 100 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 510) (rev := true) (d := 100) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 116 10 100 = [153, 164] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5170 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 509 → positive (val t A B rest) [286, 403] := by
  intro hv
  have hr : Selector.realizes t A B 100 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 509) (rev := false) (d := 100) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 234 111 116 10 112 = [286, 403] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5171 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 510 → positive (val t A B rest) [52, 169] := by
  intro hv
  have hr : Selector.realizes t B A 100 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 510) (rev := true) (d := 100) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 116 10 112 = [52, 169] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5182 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 509 → positive (val t A B rest) [322, 329, 347] := by
  intro hv
  have hr : Selector.realizes t A B 100 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 509) (rev := false) (d := 100) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 234 111 116 70 48 = [322, 329, 347] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5197 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 510 → positive (val t A B rest) [78, 142, 228] := by
  intro hv
  have hr : Selector.realizes t B A 100 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 510) (rev := true) (d := 100) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 116 2 112 = [78, 142, 228] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5199 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 510 → positive (val t A B rest) [115, 169, 228] := by
  intro hv
  have hr : Selector.realizes t B A 100 11 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 510) (rev := true) (d := 100) (i := 11) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 116 1 112 = [115, 169, 228] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5352 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 511 → positive (val t A B rest) [292] := by
  intro hv
  have hr : Selector.realizes t A B 100 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 511) (rev := false) (d := 100) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 234 109 118 37 82 = [292] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5353 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 512 → positive (val t A B rest) [58] := by
  intro hv
  have hr : Selector.realizes t B A 100 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 512) (rev := true) (d := 100) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 118 37 82 = [58] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5354 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 511 → positive (val t A B rest) [319] := by
  intro hv
  have hr : Selector.realizes t A B 100 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 511) (rev := false) (d := 100) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 234 109 118 41 70 = [319] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5355 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 512 → positive (val t A B rest) [85] := by
  intro hv
  have hr : Selector.realizes t B A 100 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 512) (rev := true) (d := 100) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 118 41 70 = [85] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5356 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 511 → positive (val t A B rest) [356] := by
  intro hv
  have hr : Selector.realizes t A B 100 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 511) (rev := false) (d := 100) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 234 109 118 41 82 = [356] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5357 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 512 → positive (val t A B rest) [122] := by
  intro hv
  have hr : Selector.realizes t B A 100 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 512) (rev := true) (d := 100) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 118 41 82 = [122] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5358 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 511 → positive (val t A B rest) [366] := by
  intro hv
  have hr : Selector.realizes t A B 100 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 511) (rev := false) (d := 100) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 234 109 118 41 66 = [366] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5359 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 512 → positive (val t A B rest) [132] := by
  intro hv
  have hr : Selector.realizes t B A 100 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 512) (rev := true) (d := 100) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 118 41 66 = [132] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5361 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 512 → positive (val t A B rest) [193] := by
  intro hv
  have hr : Selector.realizes t B A 100 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 512) (rev := true) (d := 100) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 118 33 82 = [193] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5367 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 512 → positive (val t A B rest) [48, 68] := by
  intro hv
  have hr : Selector.realizes t B A 100 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 512) (rev := true) (d := 100) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 118 37 66 = [48, 68] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5370 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 511 → positive (val t A B rest) [320, 321] := by
  intro hv
  have hr : Selector.realizes t A B 100 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 511) (rev := false) (d := 100) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 234 109 118 41 6 = [320, 321] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5371 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 512 → positive (val t A B rest) [86, 87] := by
  intro hv
  have hr : Selector.realizes t B A 100 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 512) (rev := true) (d := 100) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 118 41 6 = [86, 87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5373 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 512 → positive (val t A B rest) [88, 91] := by
  intro hv
  have hr : Selector.realizes t B A 100 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 512) (rev := true) (d := 100) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 118 9 70 = [88, 91] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5374 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 511 → positive (val t A B rest) [329, 339] := by
  intro hv
  have hr : Selector.realizes t A B 100 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 511) (rev := false) (d := 100) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 234 109 118 33 70 = [329, 339] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5378 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 511 → positive (val t A B rest) [357, 358] := by
  intro hv
  have hr : Selector.realizes t A B 100 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 511) (rev := false) (d := 100) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 234 109 118 41 18 = [357, 358] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5379 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 512 → positive (val t A B rest) [123, 124] := by
  intro hv
  have hr : Selector.realizes t B A 100 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 512) (rev := true) (d := 100) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 118 41 18 = [123, 124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5382 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 511 → positive (val t A B rest) [357, 367] := by
  intro hv
  have hr : Selector.realizes t A B 100 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 511) (rev := false) (d := 100) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 234 109 118 41 68 = [357, 367] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5383 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 512 → positive (val t A B rest) [123, 133] := by
  intro hv
  have hr : Selector.realizes t B A 100 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 512) (rev := true) (d := 100) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 118 41 68 = [123, 133] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5384 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 511 → positive (val t A B rest) [320, 368] := by
  intro hv
  have hr : Selector.realizes t A B 100 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 511) (rev := false) (d := 100) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 234 109 118 41 80 = [320, 368] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5385 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 512 → positive (val t A B rest) [86, 134] := by
  intro hv
  have hr : Selector.realizes t B A 100 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 512) (rev := true) (d := 100) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 118 41 80 = [86, 134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5394 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 511 → positive (val t A B rest) [321, 358, 369] := by
  intro hv
  have hr : Selector.realizes t A B 100 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 511) (rev := false) (d := 100) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 234 109 118 41 64 = [321, 358, 369] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5395 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 512 → positive (val t A B rest) [87, 124, 135] := by
  intro hv
  have hr : Selector.realizes t B A 100 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 512) (rev := true) (d := 100) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 118 41 64 = [87, 124, 135] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5396 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 511 → positive (val t A B rest) [367, 368, 369] := by
  intro hv
  have hr : Selector.realizes t A B 100 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 511) (rev := false) (d := 100) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 234 109 118 41 2 = [367, 368, 369] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5397 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 512 → positive (val t A B rest) [133, 134, 135] := by
  intro hv
  have hr : Selector.realizes t B A 100 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 512) (rev := true) (d := 100) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 118 41 2 = [133, 134, 135] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5398 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 511 → positive (val t A B rest) [245, 360, 371] := by
  intro hv
  have hr : Selector.realizes t A B 100 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 511) (rev := false) (d := 100) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 234 109 118 9 100 = [245, 360, 371] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5399 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 512 → positive (val t A B rest) [11, 126, 137] := by
  intro hv
  have hr : Selector.realizes t B A 100 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 512) (rev := true) (d := 100) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 118 9 100 = [11, 126, 137] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5407 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 512 → positive (val t A B rest) [21, 126, 198] := by
  intro hv
  have hr : Selector.realizes t B A 100 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 512) (rev := true) (d := 100) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 118 100 18 = [21, 126, 198] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5409 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 512 → positive (val t A B rest) [25, 62, 203] := by
  intro hv
  have hr : Selector.realizes t B A 100 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 512) (rev := true) (d := 100) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 109 118 104 18 = [25, 62, 203] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5588 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 513 → positive (val t A B rest) [235] := by
  intro hv
  have hr : Selector.realizes t A B 100 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 513) (rev := false) (d := 100) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 234 103 124 7 104 = [235] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5589 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 514 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 100 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 514) (rev := true) (d := 100) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 103 124 7 104 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5590 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 513 → positive (val t A B rest) [239] := by
  intro hv
  have hr : Selector.realizes t A B 100 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 513) (rev := false) (d := 100) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 234 103 124 7 112 = [239] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5591 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 514 → positive (val t A B rest) [5] := by
  intro hv
  have hr : Selector.realizes t B A 100 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 514) (rev := true) (d := 100) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 103 124 7 112 = [5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5592 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 513 → positive (val t A B rest) [243] := by
  intro hv
  have hr : Selector.realizes t A B 100 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 513) (rev := false) (d := 100) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 234 103 124 7 96 = [243] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5593 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 514 → positive (val t A B rest) [9] := by
  intro hv
  have hr : Selector.realizes t B A 100 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 514) (rev := true) (d := 100) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 103 124 7 96 = [9] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5594 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 513 → positive (val t A B rest) [236, 237] := by
  intro hv
  have hr : Selector.realizes t A B 100 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 513) (rev := false) (d := 100) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 234 103 124 7 40 = [236, 237] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5595 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 514 → positive (val t A B rest) [2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 100 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 514) (rev := true) (d := 100) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 103 124 7 40 = [2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5596 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 513 → positive (val t A B rest) [238, 240] := by
  intro hv
  have hr : Selector.realizes t A B 100 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 513) (rev := false) (d := 100) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 234 103 124 7 48 = [238, 240] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5597 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 514 → positive (val t A B rest) [4, 6] := by
  intro hv
  have hr : Selector.realizes t B A 100 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 514) (rev := true) (d := 100) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 103 124 7 48 = [4, 6] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5598 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 513 → positive (val t A B rest) [238, 241] := by
  intro hv
  have hr : Selector.realizes t A B 100 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 513) (rev := false) (d := 100) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 234 103 124 7 72 = [238, 241] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5599 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 514 → positive (val t A B rest) [4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 100 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 514) (rev := true) (d := 100) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 103 124 7 72 = [4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5600 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 513 → positive (val t A B rest) [236, 242] := by
  intro hv
  have hr : Selector.realizes t A B 100 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 513) (rev := false) (d := 100) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 234 103 124 7 80 = [236, 242] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5601 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 514 → positive (val t A B rest) [2, 8] := by
  intro hv
  have hr : Selector.realizes t B A 100 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 514) (rev := true) (d := 100) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 103 124 7 80 = [2, 8] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5604 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 513 → positive (val t A B rest) [249, 275] := by
  intro hv
  have hr : Selector.realizes t A B 100 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 513) (rev := false) (d := 100) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 234 103 124 3 112 = [249, 275] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5610 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 513 → positive (val t A B rest) [333, 344] := by
  intro hv
  have hr : Selector.realizes t A B 100 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 513) (rev := false) (d := 100) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 234 103 124 6 104 = [333, 344] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5612 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 513 → positive (val t A B rest) [323, 349] := by
  intro hv
  have hr : Selector.realizes t A B 100 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 513) (rev := false) (d := 100) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 234 103 124 6 112 = [323, 349] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5614 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 513 → positive (val t A B rest) [237, 240, 244] := by
  intro hv
  have hr : Selector.realizes t A B 100 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 513) (rev := false) (d := 100) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 234 103 124 7 64 = [237, 240, 244] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5615 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 514 → positive (val t A B rest) [3, 6, 10] := by
  intro hv
  have hr : Selector.realizes t B A 100 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 514) (rev := true) (d := 100) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 103 124 7 64 = [3, 6, 10] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5617 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 514 → positive (val t A B rest) [7, 8, 10] := by
  intro hv
  have hr : Selector.realizes t B A 100 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 514) (rev := true) (d := 100) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 103 124 7 32 = [7, 8, 10] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5618 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 513 → positive (val t A B rest) [245, 255, 265] := by
  intro hv
  have hr : Selector.realizes t A B 100 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 513) (rev := false) (d := 100) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 234 103 124 3 100 = [245, 255, 265] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5619 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 514 → positive (val t A B rest) [11, 21, 31] := by
  intro hv
  have hr : Selector.realizes t B A 100 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 514) (rev := true) (d := 100) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 0 103 124 3 100 = [11, 21, 31] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5780 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 515 → positive (val t A B rest) [282] := by
  intro hv
  have hr : Selector.realizes t A B 100 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 515) (rev := false) (d := 100) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 234 101 126 37 74 = [282] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5781 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 516 → positive (val t A B rest) [48] := by
  intro hv
  have hr : Selector.realizes t B A 100 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 516) (rev := true) (d := 100) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 101 126 37 74 = [48] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5782 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 515 → positive (val t A B rest) [292] := by
  intro hv
  have hr : Selector.realizes t A B 100 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 515) (rev := false) (d := 100) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 234 101 126 37 82 = [292] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5783 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 516 → positive (val t A B rest) [58] := by
  intro hv
  have hr : Selector.realizes t B A 100 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 516) (rev := true) (d := 100) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 101 126 37 82 = [58] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5785 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 516 → positive (val t A B rest) [68] := by
  intro hv
  have hr : Selector.realizes t B A 100 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 516) (rev := true) (d := 100) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 101 126 37 66 = [68] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5787 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 516 → positive (val t A B rest) [49, 50] := by
  intro hv
  have hr : Selector.realizes t B A 100 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 516) (rev := true) (d := 100) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 101 126 37 10 = [49, 50] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5788 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 515 → positive (val t A B rest) [285, 288] := by
  intro hv
  have hr : Selector.realizes t A B 100 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 515) (rev := false) (d := 100) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 234 101 126 5 74 = [285, 288] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5791 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 516 → positive (val t A B rest) [59, 60] := by
  intro hv
  have hr : Selector.realizes t B A 100 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 516) (rev := true) (d := 100) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 101 126 37 18 = [59, 60] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5795 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 516 → positive (val t A B rest) [59, 69] := by
  intro hv
  have hr : Selector.realizes t B A 100 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 516) (rev := true) (d := 100) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 101 126 37 72 = [59, 69] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5797 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 516 → positive (val t A B rest) [49, 70] := by
  intro hv
  have hr : Selector.realizes t B A 100 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 516) (rev := true) (d := 100) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 101 126 37 80 = [49, 70] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5807 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 516 → positive (val t A B rest) [50, 60, 71] := by
  intro hv
  have hr : Selector.realizes t B A 100 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 516) (rev := true) (d := 100) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 101 126 37 64 = [50, 60, 71] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5809 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 516 → positive (val t A B rest) [69, 70, 71] := by
  intro hv
  have hr : Selector.realizes t B A 100 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 516) (rev := true) (d := 100) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 101 126 37 2 = [69, 70, 71] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row5810 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 515 → positive (val t A B rest) [235, 296, 307] := by
  intro hv
  have hr : Selector.realizes t A B 100 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 515) (rev := false) (d := 100) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 234 101 126 5 104 = [235, 296, 307] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5812 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 515 → positive (val t A B rest) [239, 286, 312] := by
  intro hv
  have hr : Selector.realizes t A B 100 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 515) (rev := false) (d := 100) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 234 101 126 5 112 = [239, 286, 312] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5816 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 515 → positive (val t A B rest) [319, 329, 339] := by
  intro hv
  have hr : Selector.realizes t A B 100 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 515) (rev := false) (d := 100) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 234 101 126 33 70 = [319, 329, 339] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5818 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 515 → positive (val t A B rest) [245, 387, 398] := by
  intro hv
  have hr : Selector.realizes t A B 100 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 515) (rev := false) (d := 100) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 234 101 126 100 10 = [245, 387, 398] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5820 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 515 → positive (val t A B rest) [255, 360, 432] := by
  intro hv
  have hr : Selector.realizes t A B 100 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 515) (rev := false) (d := 100) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 234 101 126 100 18 = [255, 360, 432] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5828 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 515 → positive (val t A B rest) [265, 371, 415, 450] := by
  intro hv
  have hr : Selector.realizes t A B 100 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 515) (rev := false) (d := 100) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 234 101 126 100 2 = [265, 371, 415, 450] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row5970 (agree : Realizes G t 35616) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [501, 503, 505, 507, 509, 511, 513, 515] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 100, ∀ j ∉ Joint.decode 100, Census.bit 35616 i j = true →
      (19 : Nat).testBit i.val ≠ (19 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 100) :=
    ⟨by decide,fun i => (19 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 100).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 100 →
      (univ \ Joint.decode 100).min' (by decide) ∈ J →
      ∃ i ∈ ([27, 25, 19, 17, 11, 9, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 501) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 501) (rev := false) (d := 100) (i := 27) (by decide) rfl).mpr
      (show Selector.realizes t A B 100 27 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 503) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 503) (rev := false) (d := 100) (i := 25) (by decide) rfl).mpr
      (show Selector.realizes t A B 100 25 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 505) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 505) (rev := false) (d := 100) (i := 19) (by decide) rfl).mpr
      (show Selector.realizes t A B 100 19 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 507) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 507) (rev := false) (d := 100) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t A B 100 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 509) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 509) (rev := false) (d := 100) (i := 11) (by decide) rfl).mpr
      (show Selector.realizes t A B 100 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 511) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 511) (rev := false) (d := 100) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t A B 100 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 513) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 513) (rev := false) (d := 100) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t A B 100 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 515) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 515) (rev := false) (d := 100) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 100 1 from ⟨z,hi⟩)

theorem row5971 (agree : Realizes G t 35616) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [502, 504, 506, 508, 510, 512, 514, 516] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 100, ∀ j ∉ Joint.decode 100, Census.bit 35616 i j = true →
      (19 : Nat).testBit i.val ≠ (19 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 100) :=
    ⟨by decide,fun i => (19 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 100).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 100 →
      (univ \ Joint.decode 100).min' (by decide) ∈ J →
      ∃ i ∈ ([27, 25, 19, 17, 11, 9, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 502) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 502) (rev := true) (d := 100) (i := 27) (by decide) rfl).mpr
      (show Selector.realizes t B A 100 27 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 504) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 504) (rev := true) (d := 100) (i := 25) (by decide) rfl).mpr
      (show Selector.realizes t B A 100 25 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 506) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 506) (rev := true) (d := 100) (i := 19) (by decide) rfl).mpr
      (show Selector.realizes t B A 100 19 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 508) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 508) (rev := true) (d := 100) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t B A 100 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 510) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 510) (rev := true) (d := 100) (i := 11) (by decide) rfl).mpr
      (show Selector.realizes t B A 100 11 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 512) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 512) (rev := true) (d := 100) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t B A 100 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 514) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 514) (rev := true) (d := 100) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t B A 100 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 516) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 516) (rev := true) (d := 100) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 100 1 from ⟨z,hi⟩)

theorem row5972 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 517 → positive (val t A B rest) [235, 238, 241] := by
  intro hv
  have hr : Selector.realizes t A B 88 39 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 517) (rev := false) (d := 88) (i := 39) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 88 7 72 = [235, 238, 241] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6110 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 519 → positive (val t A B rest) [282] := by
  intro hv
  have hr : Selector.realizes t A B 88 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 519) (rev := false) (d := 88) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 234 125 90 37 74 = [282] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6116 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 519 → positive (val t A B rest) [356] := by
  intro hv
  have hr : Selector.realizes t A B 88 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 519) (rev := false) (d := 88) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 234 125 90 41 82 = [356] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6334 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 521 → positive (val t A B rest) [320, 356, 368] := by
  intro hv
  have hr : Selector.realizes t A B 88 35 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 521) (rev := false) (d := 88) (i := 35) (by decide) rfl).mp hv
  have h : rowsFast raw 234 123 92 41 80 = [320, 356, 368] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6464 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 523 → positive (val t A B rest) [319] := by
  intro hv
  have hr : Selector.realizes t A B 88 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 523) (rev := false) (d := 88) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 234 121 94 41 70 = [319] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6470 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 523 → positive (val t A B rest) [356] := by
  intro hv
  have hr : Selector.realizes t A B 88 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 523) (rev := false) (d := 88) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 234 121 94 41 82 = [356] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6502 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 523 → positive (val t A B rest) [282, 393] := by
  intro hv
  have hr : Selector.realizes t A B 88 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 523) (rev := false) (d := 88) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 234 121 94 33 74 = [282, 393] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6688 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 525 → positive (val t A B rest) [235] := by
  intro hv
  have hr : Selector.realizes t A B 88 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 525) (rev := false) (d := 88) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 234 95 120 7 104 = [235] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6694 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 525 → positive (val t A B rest) [249] := by
  intro hv
  have hr : Selector.realizes t A B 88 7 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 525) (rev := false) (d := 88) (i := 7) (by decide) rfl).mp hv
  have h : rowsFast raw 234 95 120 11 112 = [249] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row6912 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 527 → positive (val t A B rest) [249, 323, 376] := by
  intro hv
  have hr : Selector.realizes t A B 88 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 527) (rev := false) (d := 88) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 234 93 122 9 112 = [249, 323, 376] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7110 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 529 → positive (val t A B rest) [249] := by
  intro hv
  have hr : Selector.realizes t A B 88 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 529) (rev := false) (d := 88) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 234 91 124 11 112 = [249] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7146 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 529 → positive (val t A B rest) [323, 376] := by
  intro hv
  have hr : Selector.realizes t A B 88 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 529) (rev := false) (d := 88) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 234 91 124 9 112 = [323, 376] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7340 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 531 → positive (val t A B rest) [249, 323, 376] := by
  intro hv
  have hr : Selector.realizes t A B 88 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 531) (rev := false) (d := 88) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 234 89 126 9 112 = [249, 323, 376] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row7520 (agree : Realizes G t 35616) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [517, 519, 521, 523, 525, 527, 529, 531] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 88, ∀ j ∉ Joint.decode 88, Census.bit 35616 i j = true →
      (37 : Nat).testBit i.val ≠ (37 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 88) :=
    ⟨by decide,fun i => (37 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 88).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 88 →
      (univ \ Joint.decode 88).min' (by decide) ∈ J →
      ∃ i ∈ ([39, 37, 35, 33, 7, 5, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 517) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 517) (rev := false) (d := 88) (i := 39) (by decide) rfl).mpr
      (show Selector.realizes t A B 88 39 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 519) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 519) (rev := false) (d := 88) (i := 37) (by decide) rfl).mpr
      (show Selector.realizes t A B 88 37 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 521) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 521) (rev := false) (d := 88) (i := 35) (by decide) rfl).mpr
      (show Selector.realizes t A B 88 35 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 523) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 523) (rev := false) (d := 88) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t A B 88 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 525) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 525) (rev := false) (d := 88) (i := 7) (by decide) rfl).mpr
      (show Selector.realizes t A B 88 7 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 527) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 527) (rev := false) (d := 88) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t A B 88 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 529) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 529) (rev := false) (d := 88) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t A B 88 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 531) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 531) (rev := false) (d := 88) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 88 1 from ⟨z,hi⟩)

theorem row9072 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 549 → positive (val t A B rest) [292] := by
  intro hv
  have hr : Selector.realizes t A B 82 45 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 549) (rev := false) (d := 82) (i := 45) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 82 37 82 = [292] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9074 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 549 → positive (val t A B rest) [356] := by
  intro hv
  have hr : Selector.realizes t A B 82 45 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 549) (rev := false) (d := 82) (i := 45) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 82 41 82 = [356] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9083 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 550 → positive (val t A B rest) [48, 68] := by
  intro hv
  have hr : Selector.realizes t B A 82 45 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 550) (rev := true) (d := 82) (i := 45) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 82 37 66 = [48, 68] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9090 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 549 → positive (val t A B rest) [319, 366] := by
  intro hv
  have hr : Selector.realizes t A B 82 45 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 549) (rev := false) (d := 82) (i := 45) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 82 41 66 = [319, 366] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9098 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 549 → positive (val t A B rest) [236, 239, 242] := by
  intro hv
  have hr : Selector.realizes t A B 82 45 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 549) (rev := false) (d := 82) (i := 45) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 82 7 80 = [236, 239, 242] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9102 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 549 → positive (val t A B rest) [329, 383, 410] := by
  intro hv
  have hr : Selector.realizes t A B 82 45 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 549) (rev := false) (d := 82) (i := 45) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 82 49 66 = [329, 383, 410] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9229 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 552 → positive (val t A B rest) [85] := by
  intro hv
  have hr : Selector.realizes t B A 82 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 552) (rev := true) (d := 82) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 86 41 70 = [85] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9232 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 551 → positive (val t A B rest) [339] := by
  intro hv
  have hr : Selector.realizes t A B 82 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 551) (rev := false) (d := 82) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 234 123 86 33 70 = [339] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9234 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 551 → positive (val t A B rest) [356] := by
  intro hv
  have hr : Selector.realizes t A B 82 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 551) (rev := false) (d := 82) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 234 123 86 41 82 = [356] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9235 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 552 → positive (val t A B rest) [122] := by
  intro hv
  have hr : Selector.realizes t B A 82 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 552) (rev := true) (d := 82) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 86 41 82 = [122] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9237 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 552 → positive (val t A B rest) [132] := by
  intro hv
  have hr : Selector.realizes t B A 82 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 552) (rev := true) (d := 82) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 86 41 66 = [132] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9240 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 551 → positive (val t A B rest) [322, 325] := by
  intro hv
  have hr : Selector.realizes t A B 82 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 551) (rev := false) (d := 82) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 234 123 86 9 70 = [322, 325] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9276 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 551 → positive (val t A B rest) [239, 323, 349] := by
  intro hv
  have hr : Selector.realizes t A B 82 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 551) (rev := false) (d := 82) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 234 123 86 112 6 = [239, 323, 349] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9446 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 553 → positive (val t A B rest) [282] := by
  intro hv
  have hr : Selector.realizes t A B 82 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 553) (rev := false) (d := 82) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 234 119 90 37 74 = [282] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9447 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 554 → positive (val t A B rest) [48] := by
  intro hv
  have hr : Selector.realizes t B A 82 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 554) (rev := true) (d := 82) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 90 37 74 = [48] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9448 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 553 → positive (val t A B rest) [292] := by
  intro hv
  have hr : Selector.realizes t A B 82 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 553) (rev := false) (d := 82) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 234 119 90 37 82 = [292] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9450 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 553 → positive (val t A B rest) [302] := by
  intro hv
  have hr : Selector.realizes t A B 82 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 553) (rev := false) (d := 82) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 234 119 90 37 66 = [302] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9476 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 553 → positive (val t A B rest) [329, 410] := by
  intro hv
  have hr : Selector.realizes t A B 82 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 553) (rev := false) (d := 82) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 234 119 90 49 66 = [329, 410] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9486 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 553 → positive (val t A B rest) [236, 239, 242] := by
  intro hv
  have hr : Selector.realizes t A B 82 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 553) (rev := false) (d := 82) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 234 119 90 7 80 = [236, 239, 242] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9664 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 555 → positive (val t A B rest) [329] := by
  intro hv
  have hr : Selector.realizes t A B 82 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 555) (rev := false) (d := 82) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 234 115 94 49 70 = [329] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9667 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 556 → positive (val t A B rest) [149] := by
  intro hv
  have hr : Selector.realizes t B A 82 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 556) (rev := true) (d := 82) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 94 49 74 = [149] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row9674 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 555 → positive (val t A B rest) [319, 339] := by
  intro hv
  have hr : Selector.realizes t A B 82 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 555) (rev := false) (d := 82) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 234 115 94 33 70 = [319, 339] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9676 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 555 → positive (val t A B rest) [322, 347] := by
  intro hv
  have hr : Selector.realizes t A B 82 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 555) (rev := false) (d := 82) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 234 115 94 48 70 = [322, 347] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9694 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 555 → positive (val t A B rest) [239, 323, 349] := by
  intro hv
  have hr : Selector.realizes t A B 82 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 555) (rev := false) (d := 82) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 234 115 94 112 6 = [239, 323, 349] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9856 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 557 → positive (val t A B rest) [239] := by
  intro hv
  have hr : Selector.realizes t A B 82 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 557) (rev := false) (d := 82) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 234 95 114 7 112 = [239] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9876 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 557 → positive (val t A B rest) [323, 349] := by
  intro hv
  have hr : Selector.realizes t A B 82 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 557) (rev := false) (d := 82) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 234 95 114 6 112 = [323, 349] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9878 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 557 → positive (val t A B rest) [323, 376] := by
  intro hv
  have hr : Selector.realizes t A B 82 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 557) (rev := false) (d := 82) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 234 95 114 9 112 = [323, 376] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9892 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 557 → positive (val t A B rest) [322, 329, 347] := by
  intro hv
  have hr : Selector.realizes t A B 82 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 557) (rev := false) (d := 82) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 234 95 114 70 48 = [322, 329, 347] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row9897 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 558 → positive (val t A B rest) [51, 149, 167] := by
  intro hv
  have hr : Selector.realizes t B A 82 13 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 558) (rev := true) (d := 82) (i := 13) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 114 74 48 = [51, 149, 167] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10046 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 559 → positive (val t A B rest) [245] := by
  intro hv
  have hr : Selector.realizes t A B 82 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 559) (rev := false) (d := 82) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 234 91 118 11 100 = [245] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10070 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 559 → positive (val t A B rest) [239, 275] := by
  intro hv
  have hr : Selector.realizes t A B 82 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 559) (rev := false) (d := 82) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 234 91 118 3 112 = [239, 275] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10074 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 559 → positive (val t A B rest) [323, 376] := by
  intro hv
  have hr : Selector.realizes t A B 82 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 559) (rev := false) (d := 82) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 234 91 118 9 112 = [323, 376] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10092 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 559 → positive (val t A B rest) [319, 322, 325] := by
  intro hv
  have hr : Selector.realizes t A B 82 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 559) (rev := false) (d := 82) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 234 91 118 9 70 = [319, 322, 325] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10094 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 559 → positive (val t A B rest) [329, 332, 335] := by
  intro hv
  have hr : Selector.realizes t A B 82 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 559) (rev := false) (d := 82) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 234 91 118 17 70 = [329, 332, 335] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10103 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 560 → positive (val t A B rest) [51, 149, 167] := by
  intro hv
  have hr : Selector.realizes t B A 82 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 560) (rev := true) (d := 82) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 91 118 74 48 = [51, 149, 167] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10114 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 559 → positive (val t A B rest) [339, 343, 347, 351] := by
  intro hv
  have hr : Selector.realizes t A B 82 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 559) (rev := false) (d := 82) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 234 91 118 1 70 = [339, 343, 347, 351] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10282 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 561 → positive (val t A B rest) [235] := by
  intro hv
  have hr : Selector.realizes t A B 82 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 561) (rev := false) (d := 82) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 234 87 122 7 104 = [235] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10290 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 561 → positive (val t A B rest) [270] := by
  intro hv
  have hr : Selector.realizes t A B 82 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 561) (rev := false) (d := 82) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 234 87 122 3 104 = [270] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10304 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 561 → positive (val t A B rest) [255, 263] := by
  intro hv
  have hr : Selector.realizes t A B 82 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 561) (rev := false) (d := 82) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 234 87 122 19 96 = [255, 263] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10312 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 561 → positive (val t A B rest) [333, 344] := by
  intro hv
  have hr : Selector.realizes t A B 82 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 561) (rev := false) (d := 82) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 234 87 122 6 104 = [333, 344] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10314 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 561 → positive (val t A B rest) [323, 349] := by
  intro hv
  have hr : Selector.realizes t A B 82 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 561) (rev := false) (d := 82) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 234 87 122 6 112 = [323, 349] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10316 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 561 → positive (val t A B rest) [333, 420] := by
  intro hv
  have hr : Selector.realizes t A B 82 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 561) (rev := false) (d := 82) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 234 87 122 17 104 = [333, 420] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10334 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 561 → positive (val t A B rest) [319, 332, 343] := by
  intro hv
  have hr : Selector.realizes t A B 82 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 561) (rev := false) (d := 82) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 234 87 122 70 40 = [319, 332, 343] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10341 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 562 → positive (val t A B rest) [149, 152, 155] := by
  intro hv
  have hr : Selector.realizes t B A 82 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 562) (rev := true) (d := 82) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 122 17 74 = [149, 152, 155] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10534 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 563 → positive (val t A B rest) [235, 270] := by
  intro hv
  have hr : Selector.realizes t A B 82 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 563) (rev := false) (d := 82) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 234 83 126 3 104 = [235, 270] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10538 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 563 → positive (val t A B rest) [333, 420] := by
  intro hv
  have hr : Selector.realizes t A B 82 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 563) (rev := false) (d := 82) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 234 83 126 17 104 = [333, 420] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10548 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 563 → positive (val t A B rest) [239, 249, 275] := by
  intro hv
  have hr : Selector.realizes t A B 82 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 563) (rev := false) (d := 82) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 234 83 126 3 112 = [239, 249, 275] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10552 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 563 → positive (val t A B rest) [329, 332, 335] := by
  intro hv
  have hr : Selector.realizes t A B 82 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 563) (rev := false) (d := 82) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 234 83 126 17 70 = [329, 332, 335] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row10555 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 564 → positive (val t A B rest) [149, 152, 155] := by
  intro hv
  have hr : Selector.realizes t B A 82 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 564) (rev := true) (d := 82) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 83 126 17 74 = [149, 152, 155] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row10708 (agree : Realizes G t 35616) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [549, 551, 553, 555, 557, 559, 561, 563] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 82, ∀ j ∉ Joint.decode 82, Census.bit 35616 i j = true →
      (41 : Nat).testBit i.val ≠ (41 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 82) :=
    ⟨by decide,fun i => (41 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 82).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 82 →
      (univ \ Joint.decode 82).min' (by decide) ∈ J →
      ∃ i ∈ ([45, 41, 37, 33, 13, 9, 5, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 549) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 549) (rev := false) (d := 82) (i := 45) (by decide) rfl).mpr
      (show Selector.realizes t A B 82 45 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 551) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 551) (rev := false) (d := 82) (i := 41) (by decide) rfl).mpr
      (show Selector.realizes t A B 82 41 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 553) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 553) (rev := false) (d := 82) (i := 37) (by decide) rfl).mpr
      (show Selector.realizes t A B 82 37 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 555) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 555) (rev := false) (d := 82) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t A B 82 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 557) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 557) (rev := false) (d := 82) (i := 13) (by decide) rfl).mpr
      (show Selector.realizes t A B 82 13 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 559) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 559) (rev := false) (d := 82) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t A B 82 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 561) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 561) (rev := false) (d := 82) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t A B 82 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 563) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 563) (rev := false) (d := 82) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 82 1 from ⟨z,hi⟩)

theorem row10709 (agree : Realizes G t 35616) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [550, 552, 554, 556, 558, 560, 562, 564] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 82, ∀ j ∉ Joint.decode 82, Census.bit 35616 i j = true →
      (41 : Nat).testBit i.val ≠ (41 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 82) :=
    ⟨by decide,fun i => (41 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 82).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 82 →
      (univ \ Joint.decode 82).min' (by decide) ∈ J →
      ∃ i ∈ ([45, 41, 37, 33, 13, 9, 5, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 550) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 550) (rev := true) (d := 82) (i := 45) (by decide) rfl).mpr
      (show Selector.realizes t B A 82 45 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 552) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 552) (rev := true) (d := 82) (i := 41) (by decide) rfl).mpr
      (show Selector.realizes t B A 82 41 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 554) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 554) (rev := true) (d := 82) (i := 37) (by decide) rfl).mpr
      (show Selector.realizes t B A 82 37 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 556) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 556) (rev := true) (d := 82) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t B A 82 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 558) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 558) (rev := true) (d := 82) (i := 13) (by decide) rfl).mpr
      (show Selector.realizes t B A 82 13 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 560) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 560) (rev := true) (d := 82) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t B A 82 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 562) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 562) (rev := true) (d := 82) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t B A 82 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 564) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 564) (rev := true) (d := 82) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 82 1 from ⟨z,hi⟩)

theorem row13932 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 597 → positive (val t A B rest) [282] := by
  intro hv
  have hr : Selector.realizes t A B 74 53 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 597) (rev := false) (d := 74) (i := 53) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 74 37 74 = [282] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13933 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 598 → positive (val t A B rest) [48] := by
  intro hv
  have hr : Selector.realizes t B A 74 53 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 598) (rev := true) (d := 74) (i := 53) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 74 37 74 = [48] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13941 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 598 → positive (val t A B rest) [51, 54] := by
  intro hv
  have hr : Selector.realizes t B A 74 53 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 598) (rev := true) (d := 74) (i := 53) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 74 5 74 = [51, 54] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row13954 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 597 → positive (val t A B rest) [329, 410] := by
  intro hv
  have hr : Selector.realizes t A B 74 53 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 597) (rev := false) (d := 74) (i := 53) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 74 49 66 = [329, 410] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13958 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 597 → positive (val t A B rest) [235, 238, 241] := by
  intro hv
  have hr : Selector.realizes t A B 74 53 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 597) (rev := false) (d := 74) (i := 53) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 74 7 72 = [235, 238, 241] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row13962 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 597 → positive (val t A B rest) [319, 356, 366] := by
  intro hv
  have hr : Selector.realizes t A B 74 53 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 597) (rev := false) (d := 74) (i := 53) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 74 41 66 = [319, 356, 366] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14088 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 599 → positive (val t A B rest) [319] := by
  intro hv
  have hr : Selector.realizes t A B 74 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 599) (rev := false) (d := 74) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 234 123 78 41 70 = [319] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14092 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 599 → positive (val t A B rest) [339] := by
  intro hv
  have hr : Selector.realizes t A B 74 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 599) (rev := false) (d := 74) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 234 123 78 33 70 = [339] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14104 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 599 → positive (val t A B rest) [332, 335] := by
  intro hv
  have hr : Selector.realizes t A B 74 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 599) (rev := false) (d := 74) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 234 123 78 17 70 = [332, 335] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14119 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 600 → positive (val t A B rest) [48, 159] := by
  intro hv
  have hr : Selector.realizes t B A 74 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 600) (rev := true) (d := 74) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 78 33 74 = [48, 159] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14306 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 601 → positive (val t A B rest) [282] := by
  intro hv
  have hr : Selector.realizes t A B 74 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 601) (rev := false) (d := 74) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 234 111 90 37 74 = [282] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14307 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 602 → positive (val t A B rest) [48] := by
  intro hv
  have hr : Selector.realizes t B A 74 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 602) (rev := true) (d := 74) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 90 37 74 = [48] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14308 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 601 → positive (val t A B rest) [292] := by
  intro hv
  have hr : Selector.realizes t A B 74 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 601) (rev := false) (d := 74) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 234 111 90 37 82 = [292] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14312 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 601 → positive (val t A B rest) [356] := by
  intro hv
  have hr : Selector.realizes t A B 74 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 601) (rev := false) (d := 74) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 234 111 90 41 82 = [356] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14319 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 602 → positive (val t A B rest) [51, 54] := by
  intro hv
  have hr : Selector.realizes t B A 74 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 602) (rev := true) (d := 74) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 90 5 74 = [51, 54] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14332 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 601 → positive (val t A B rest) [319, 366] := by
  intro hv
  have hr : Selector.realizes t A B 74 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 601) (rev := false) (d := 74) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 234 111 90 41 66 = [319, 366] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14344 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 601 → positive (val t A B rest) [235, 238, 241] := by
  intro hv
  have hr : Selector.realizes t A B 74 37 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 601) (rev := false) (d := 74) (i := 37) (by decide) rfl).mp hv
  have h : rowsFast raw 234 111 90 7 72 = [235, 238, 241] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14524 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 603 → positive (val t A B rest) [319] := by
  intro hv
  have hr : Selector.realizes t A B 74 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 603) (rev := false) (d := 74) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 234 107 94 41 70 = [319] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14534 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 603 → positive (val t A B rest) [329, 339] := by
  intro hv
  have hr : Selector.realizes t A B 74 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 603) (rev := false) (d := 74) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 234 107 94 33 70 = [329, 339] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14563 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 604 → positive (val t A B rest) [48, 149, 159] := by
  intro hv
  have hr : Selector.realizes t B A 74 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 604) (rev := true) (d := 74) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 94 33 74 = [48, 149, 159] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14716 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 605 → positive (val t A B rest) [235] := by
  intro hv
  have hr : Selector.realizes t A B 74 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 605) (rev := false) (d := 74) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 234 95 106 7 104 = [235] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14732 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 605 → positive (val t A B rest) [255, 263] := by
  intro hv
  have hr : Selector.realizes t A B 74 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 605) (rev := false) (d := 74) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 234 95 106 19 96 = [255, 263] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14738 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 605 → positive (val t A B rest) [333, 420] := by
  intro hv
  have hr : Selector.realizes t A B 74 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 605) (rev := false) (d := 74) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 234 95 106 17 104 = [333, 420] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14740 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 605 → positive (val t A B rest) [296, 437] := by
  intro hv
  have hr : Selector.realizes t A B 74 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 605) (rev := false) (d := 74) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 234 95 106 18 104 = [296, 437] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14751 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 606 → positive (val t A B rest) [48, 51, 54] := by
  intro hv
  have hr : Selector.realizes t B A 74 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 606) (rev := true) (d := 74) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 106 5 74 = [48, 51, 54] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14752 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 605 → positive (val t A B rest) [319, 332, 343] := by
  intro hv
  have hr : Selector.realizes t A B 74 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 605) (rev := false) (d := 74) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 234 95 106 70 40 = [319, 332, 343] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14763 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 606 → positive (val t A B rest) [159, 163, 167, 171] := by
  intro hv
  have hr : Selector.realizes t B A 74 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 606) (rev := true) (d := 74) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 106 1 74 = [159, 163, 167, 171] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14930 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 607 → positive (val t A B rest) [235, 270] := by
  intro hv
  have hr : Selector.realizes t A B 74 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 607) (rev := false) (d := 74) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 234 91 110 3 104 = [235, 270] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14938 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 607 → positive (val t A B rest) [333, 420] := by
  intro hv
  have hr : Selector.realizes t A B 74 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 607) (rev := false) (d := 74) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 234 91 110 17 104 = [333, 420] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14942 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 607 → positive (val t A B rest) [296, 437] := by
  intro hv
  have hr : Selector.realizes t A B 74 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 607) (rev := false) (d := 74) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 234 91 110 18 104 = [296, 437] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14954 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 607 → positive (val t A B rest) [329, 332, 335] := by
  intro hv
  have hr : Selector.realizes t A B 74 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 607) (rev := false) (d := 74) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 234 91 110 17 70 = [329, 332, 335] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row14957 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 608 → positive (val t A B rest) [149, 152, 155] := by
  intro hv
  have hr : Selector.realizes t B A 74 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 608) (rev := true) (d := 74) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 91 110 17 74 = [149, 152, 155] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row14959 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 608 → positive (val t A B rest) [48, 152, 163] := by
  intro hv
  have hr : Selector.realizes t B A 74 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 608) (rev := true) (d := 74) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 91 110 74 36 = [48, 152, 163] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15142 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 609 → positive (val t A B rest) [235] := by
  intro hv
  have hr : Selector.realizes t A B 74 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 609) (rev := false) (d := 74) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 234 79 122 7 104 = [235] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15172 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 609 → positive (val t A B rest) [333, 344] := by
  intro hv
  have hr : Selector.realizes t A B 74 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 609) (rev := false) (d := 74) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 234 79 122 6 104 = [333, 344] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15189 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 610 → positive (val t A B rest) [48, 51, 54] := by
  intro hv
  have hr : Selector.realizes t B A 74 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 610) (rev := true) (d := 74) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 122 5 74 = [48, 51, 54] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15194 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 609 → positive (val t A B rest) [319, 332, 343] := by
  intro hv
  have hr : Selector.realizes t A B 74 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 609) (rev := false) (d := 74) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 234 79 122 70 40 = [319, 332, 343] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15203 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 610 → positive (val t A B rest) [51, 149, 167] := by
  intro hv
  have hr : Selector.realizes t B A 74 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 610) (rev := true) (d := 74) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 122 74 48 = [51, 149, 167] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15212 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 609 → positive (val t A B rest) [325, 335, 339, 351] := by
  intro hv
  have hr : Selector.realizes t A B 74 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 609) (rev := false) (d := 74) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 234 79 122 70 32 = [325, 335, 339, 351] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15408 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 611 → positive (val t A B rest) [235, 259, 270] := by
  intro hv
  have hr : Selector.realizes t A B 74 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 611) (rev := false) (d := 74) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 234 75 126 3 104 = [235, 259, 270] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15412 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 611 → positive (val t A B rest) [319, 322, 325] := by
  intro hv
  have hr : Selector.realizes t A B 74 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 611) (rev := false) (d := 74) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 234 75 126 9 70 = [319, 322, 325] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row15419 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 612 → positive (val t A B rest) [48, 152, 163] := by
  intro hv
  have hr : Selector.realizes t B A 74 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 612) (rev := true) (d := 74) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 75 126 74 36 = [48, 152, 163] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15421 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 612 → positive (val t A B rest) [51, 149, 167] := by
  intro hv
  have hr : Selector.realizes t B A 74 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 612) (rev := true) (d := 74) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 75 126 74 48 = [51, 149, 167] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15427 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 612 → positive (val t A B rest) [54, 155, 159, 171] := by
  intro hv
  have hr : Selector.realizes t B A 74 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 612) (rev := true) (d := 74) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 75 126 74 32 = [54, 155, 159, 171] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row15568 (agree : Realizes G t 35616) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [597, 599, 601, 603, 605, 607, 609, 611] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 74, ∀ j ∉ Joint.decode 74, Census.bit 35616 i j = true →
      (49 : Nat).testBit i.val ≠ (49 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 74) :=
    ⟨by decide,fun i => (49 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 74).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 74 →
      (univ \ Joint.decode 74).min' (by decide) ∈ J →
      ∃ i ∈ ([53, 49, 37, 33, 21, 17, 5, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 597) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 597) (rev := false) (d := 74) (i := 53) (by decide) rfl).mpr
      (show Selector.realizes t A B 74 53 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 599) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 599) (rev := false) (d := 74) (i := 49) (by decide) rfl).mpr
      (show Selector.realizes t A B 74 49 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 601) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 601) (rev := false) (d := 74) (i := 37) (by decide) rfl).mpr
      (show Selector.realizes t A B 74 37 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 603) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 603) (rev := false) (d := 74) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t A B 74 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 605) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 605) (rev := false) (d := 74) (i := 21) (by decide) rfl).mpr
      (show Selector.realizes t A B 74 21 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 607) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 607) (rev := false) (d := 74) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t A B 74 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 609) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 609) (rev := false) (d := 74) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t A B 74 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 611) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 611) (rev := false) (d := 74) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 74 1 from ⟨z,hi⟩)

theorem row15569 (agree : Realizes G t 35616) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [598, 600, 602, 604, 606, 608, 610, 612] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 74, ∀ j ∉ Joint.decode 74, Census.bit 35616 i j = true →
      (49 : Nat).testBit i.val ≠ (49 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 74) :=
    ⟨by decide,fun i => (49 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 74).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 74 →
      (univ \ Joint.decode 74).min' (by decide) ∈ J →
      ∃ i ∈ ([53, 49, 37, 33, 21, 17, 5, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 598) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 598) (rev := true) (d := 74) (i := 53) (by decide) rfl).mpr
      (show Selector.realizes t B A 74 53 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 600) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 600) (rev := true) (d := 74) (i := 49) (by decide) rfl).mpr
      (show Selector.realizes t B A 74 49 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 602) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 602) (rev := true) (d := 74) (i := 37) (by decide) rfl).mpr
      (show Selector.realizes t B A 74 37 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 604) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 604) (rev := true) (d := 74) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t B A 74 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 606) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 606) (rev := true) (d := 74) (i := 21) (by decide) rfl).mpr
      (show Selector.realizes t B A 74 21 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 608) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 608) (rev := true) (d := 74) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t B A 74 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 610) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 610) (rev := true) (d := 74) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t B A 74 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 612) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 612) (rev := true) (d := 74) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 74 1 from ⟨z,hi⟩)

theorem row17242 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 629 → positive (val t A B rest) [319] := by
  intro hv
  have hr : Selector.realizes t A B 70 57 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 629) (rev := false) (d := 70) (i := 57) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 70 41 70 = [319] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17244 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 629 → positive (val t A B rest) [329] := by
  intro hv
  have hr : Selector.realizes t A B 70 57 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 629) (rev := false) (d := 70) (i := 57) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 70 49 70 = [329] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17246 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 629 → positive (val t A B rest) [339] := by
  intro hv
  have hr : Selector.realizes t A B 70 57 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 629) (rev := false) (d := 70) (i := 57) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 70 33 70 = [339] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17254 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 629 → positive (val t A B rest) [332, 335] := by
  intro hv
  have hr : Selector.realizes t A B 70 57 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 629) (rev := false) (d := 70) (i := 57) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 70 17 70 = [332, 335] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17258 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 629 → positive (val t A B rest) [322, 347] := by
  intro hv
  have hr : Selector.realizes t A B 70 57 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 629) (rev := false) (d := 70) (i := 57) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 70 48 70 = [322, 347] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17273 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 630 → positive (val t A B rest) [48, 58, 68] := by
  intro hv
  have hr : Selector.realizes t B A 70 57 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 630) (rev := true) (d := 70) (i := 57) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 70 37 66 = [48, 58, 68] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17398 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 631 → positive (val t A B rest) [282] := by
  intro hv
  have hr : Selector.realizes t A B 70 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 631) (rev := false) (d := 70) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 234 119 78 37 74 = [282] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17400 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 631 → positive (val t A B rest) [329] := by
  intro hv
  have hr : Selector.realizes t A B 70 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 631) (rev := false) (d := 70) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 234 119 78 49 70 = [329] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17418 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 631 → positive (val t A B rest) [332, 335] := by
  intro hv
  have hr : Selector.realizes t A B 70 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 631) (rev := false) (d := 70) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 234 119 78 17 70 = [332, 335] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17420 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 631 → positive (val t A B rest) [319, 339] := by
  intro hv
  have hr : Selector.realizes t A B 70 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 631) (rev := false) (d := 70) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 234 119 78 33 70 = [319, 339] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17422 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 631 → positive (val t A B rest) [322, 347] := by
  intro hv
  have hr : Selector.realizes t A B 70 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 631) (rev := false) (d := 70) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 234 119 78 48 70 = [322, 347] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17431 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 632 → positive (val t A B rest) [51, 167] := by
  intro hv
  have hr : Selector.realizes t B A 70 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 632) (rev := true) (d := 70) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 78 48 74 = [51, 167] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17436 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 631 → positive (val t A B rest) [235, 238, 241] := by
  intro hv
  have hr : Selector.realizes t A B 70 49 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 631) (rev := false) (d := 70) (i := 49) (by decide) rfl).mp hv
  have h : rowsFast raw 234 119 78 7 72 = [235, 238, 241] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17618 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 633 → positive (val t A B rest) [319] := by
  intro hv
  have hr : Selector.realizes t A B 70 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 633) (rev := false) (d := 70) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 234 111 86 41 70 = [319] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17631 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 634 → positive (val t A B rest) [48, 68] := by
  intro hv
  have hr : Selector.realizes t B A 70 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 634) (rev := true) (d := 70) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 86 37 66 = [48, 68] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17638 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 633 → positive (val t A B rest) [329, 339] := by
  intro hv
  have hr : Selector.realizes t A B 70 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 633) (rev := false) (d := 70) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 234 111 86 33 70 = [329, 339] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17640 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 633 → positive (val t A B rest) [332, 343] := by
  intro hv
  have hr : Selector.realizes t A B 70 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 633) (rev := false) (d := 70) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 234 111 86 40 70 = [332, 343] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17654 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 633 → positive (val t A B rest) [236, 239, 242] := by
  intro hv
  have hr : Selector.realizes t A B 70 41 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 633) (rev := false) (d := 70) (i := 41) (by decide) rfl).mp hv
  have h : rowsFast raw 234 111 86 7 80 = [236, 239, 242] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17834 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 635 → positive (val t A B rest) [282] := by
  intro hv
  have hr : Selector.realizes t A B 70 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 635) (rev := false) (d := 70) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 234 103 94 37 74 = [282] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17843 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 636 → positive (val t A B rest) [51, 54] := by
  intro hv
  have hr : Selector.realizes t B A 70 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 636) (rev := true) (d := 70) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 0 103 94 5 74 = [51, 54] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row17860 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 635 → positive (val t A B rest) [235, 238, 241] := by
  intro hv
  have hr : Selector.realizes t A B 70 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 635) (rev := false) (d := 70) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 234 103 94 7 72 = [235, 238, 241] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row17870 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 635 → positive (val t A B rest) [319, 329, 339] := by
  intro hv
  have hr : Selector.realizes t A B 70 33 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 635) (rev := false) (d := 70) (i := 33) (by decide) rfl).mp hv
  have h : rowsFast raw 234 103 94 33 70 = [319, 329, 339] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18026 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 637 → positive (val t A B rest) [245] := by
  intro hv
  have hr : Selector.realizes t A B 70 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 637) (rev := false) (d := 70) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 234 95 102 11 100 = [245] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18027 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 638 → positive (val t A B rest) [11] := by
  intro hv
  have hr : Selector.realizes t B A 70 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 638) (rev := true) (d := 70) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 102 11 100 = [11] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18028 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 637 → positive (val t A B rest) [255] := by
  intro hv
  have hr : Selector.realizes t A B 70 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 637) (rev := false) (d := 70) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 234 95 102 19 100 = [255] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18030 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 637 → positive (val t A B rest) [265] := by
  intro hv
  have hr : Selector.realizes t A B 70 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 637) (rev := false) (d := 70) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 234 95 102 3 100 = [265] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18031 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 638 → positive (val t A B rest) [31] := by
  intro hv
  have hr : Selector.realizes t B A 70 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 638) (rev := true) (d := 70) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 102 3 100 = [31] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18047 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 638 → positive (val t A B rest) [153, 164] := by
  intro hv
  have hr : Selector.realizes t B A 70 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 638) (rev := true) (d := 70) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 102 10 100 = [153, 164] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18049 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 638 → positive (val t A B rest) [153, 181] := by
  intro hv
  have hr : Selector.realizes t B A 70 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 638) (rev := true) (d := 70) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 102 17 100 = [153, 181] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18060 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 637 → positive (val t A B rest) [319, 322, 325] := by
  intro hv
  have hr : Selector.realizes t A B 70 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 637) (rev := false) (d := 70) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 234 95 102 9 70 = [319, 322, 325] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18062 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 637 → positive (val t A B rest) [329, 332, 335] := by
  intro hv
  have hr : Selector.realizes t A B 70 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 637) (rev := false) (d := 70) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 234 95 102 17 70 = [329, 332, 335] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18068 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 637 → positive (val t A B rest) [371, 415, 450] := by
  intro hv
  have hr : Selector.realizes t A B 70 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 637) (rev := false) (d := 70) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 234 95 102 2 100 = [371, 415, 450] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18071 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 638 → positive (val t A B rest) [164, 198, 216] := by
  intro hv
  have hr : Selector.realizes t B A 70 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 638) (rev := true) (d := 70) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 102 1 100 = [164, 198, 216] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18072 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 637 → positive (val t A B rest) [339, 343, 347, 351] := by
  intro hv
  have hr : Selector.realizes t A B 70 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 637) (rev := false) (d := 70) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 234 95 102 1 70 = [339, 343, 347, 351] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18080 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 637 → positive (val t A B rest) [323, 327, 364, 376, 381] := by
  intro hv
  have hr : Selector.realizes t A B 70 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 637) (rev := false) (d := 70) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 234 95 102 9 96 = [323, 327, 364, 376, 381] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18216 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 639 → positive (val t A B rest) [235] := by
  intro hv
  have hr : Selector.realizes t A B 70 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 639) (rev := false) (d := 70) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 234 87 110 7 104 = [235] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18218 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 639 → positive (val t A B rest) [255] := by
  intro hv
  have hr : Selector.realizes t A B 70 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 639) (rev := false) (d := 70) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 234 87 110 19 100 = [255] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18226 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 639 → positive (val t A B rest) [236, 237] := by
  intro hv
  have hr : Selector.realizes t A B 70 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 639) (rev := false) (d := 70) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 234 87 110 7 40 = [236, 237] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18228 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 639 → positive (val t A B rest) [238, 241] := by
  intro hv
  have hr : Selector.realizes t A B 70 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 639) (rev := false) (d := 70) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 234 87 110 7 72 = [238, 241] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18244 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 639 → positive (val t A B rest) [333, 344] := by
  intro hv
  have hr : Selector.realizes t A B 70 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 639) (rev := false) (d := 70) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 234 87 110 6 104 = [333, 344] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18248 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 639 → positive (val t A B rest) [333, 420] := by
  intro hv
  have hr : Selector.realizes t A B 70 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 639) (rev := false) (d := 70) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 234 87 110 17 104 = [333, 420] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18252 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 639 → positive (val t A B rest) [296, 437] := by
  intro hv
  have hr : Selector.realizes t A B 70 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 639) (rev := false) (d := 70) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 234 87 110 18 104 = [296, 437] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18263 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 640 → positive (val t A B rest) [48, 51, 54] := by
  intro hv
  have hr : Selector.realizes t B A 70 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 640) (rev := true) (d := 70) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 110 5 74 = [48, 51, 54] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18264 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 639 → positive (val t A B rest) [329, 332, 335] := by
  intro hv
  have hr : Selector.realizes t A B 70 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 639) (rev := false) (d := 70) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 234 87 110 17 70 = [329, 332, 335] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18266 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 639 → positive (val t A B rest) [319, 332, 343] := by
  intro hv
  have hr : Selector.realizes t A B 70 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 639) (rev := false) (d := 70) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 234 87 110 70 40 = [319, 332, 343] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18452 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 641 → positive (val t A B rest) [239] := by
  intro hv
  have hr : Selector.realizes t A B 70 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 641) (rev := false) (d := 70) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 234 79 118 7 112 = [239] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18466 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 641 → positive (val t A B rest) [235, 243] := by
  intro hv
  have hr : Selector.realizes t A B 70 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 641) (rev := false) (d := 70) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 234 79 118 7 96 = [235, 243] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18480 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 641 → positive (val t A B rest) [323, 349] := by
  intro hv
  have hr : Selector.realizes t A B 70 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 641) (rev := false) (d := 70) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 234 79 118 6 112 = [323, 349] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18500 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 641 → positive (val t A B rest) [319, 322, 325] := by
  intro hv
  have hr : Selector.realizes t A B 70 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 641) (rev := false) (d := 70) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 234 79 118 9 70 = [319, 322, 325] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18502 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 641 → positive (val t A B rest) [322, 329, 347] := by
  intro hv
  have hr : Selector.realizes t A B 70 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 641) (rev := false) (d := 70) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 234 79 118 70 48 = [322, 329, 347] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18511 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 642 → positive (val t A B rest) [51, 149, 167] := by
  intro hv
  have hr : Selector.realizes t B A 70 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 642) (rev := true) (d := 70) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 118 74 48 = [51, 149, 167] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18688 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 643 → positive (val t A B rest) [235] := by
  intro hv
  have hr : Selector.realizes t A B 70 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 643) (rev := false) (d := 70) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 234 71 126 7 104 = [235] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18690 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 643 → positive (val t A B rest) [239] := by
  intro hv
  have hr : Selector.realizes t A B 70 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 643) (rev := false) (d := 70) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 234 71 126 7 112 = [239] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18694 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 643 → positive (val t A B rest) [236, 237] := by
  intro hv
  have hr : Selector.realizes t A B 70 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 643) (rev := false) (d := 70) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 234 71 126 7 40 = [236, 237] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18698 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 643 → positive (val t A B rest) [238, 241] := by
  intro hv
  have hr : Selector.realizes t A B 70 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 643) (rev := false) (d := 70) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 234 71 126 7 72 = [238, 241] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18710 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 643 → positive (val t A B rest) [333, 344] := by
  intro hv
  have hr : Selector.realizes t A B 70 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 643) (rev := false) (d := 70) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 234 71 126 6 104 = [333, 344] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18723 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 644 → positive (val t A B rest) [48, 51, 54] := by
  intro hv
  have hr : Selector.realizes t B A 70 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 644) (rev := true) (d := 70) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 0 71 126 5 74 = [48, 51, 54] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row18728 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 643 → positive (val t A B rest) [319, 332, 343] := by
  intro hv
  have hr : Selector.realizes t A B 70 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 643) (rev := false) (d := 70) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 234 71 126 70 40 = [319, 332, 343] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18730 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 643 → positive (val t A B rest) [322, 329, 347] := by
  intro hv
  have hr : Selector.realizes t A B 70 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 643) (rev := false) (d := 70) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 234 71 126 70 48 = [322, 329, 347] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18736 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 643 → positive (val t A B rest) [325, 335, 339, 351] := by
  intro hv
  have hr : Selector.realizes t A B 70 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 643) (rev := false) (d := 70) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 234 71 126 70 32 = [325, 335, 339, 351] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row18878 (agree : Realizes G t 35616) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [629, 631, 633, 635, 637, 639, 641, 643] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 70, ∀ j ∉ Joint.decode 70, Census.bit 35616 i j = true →
      (49 : Nat).testBit i.val ≠ (49 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 70) :=
    ⟨by decide,fun i => (49 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 70).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 70 →
      (univ \ Joint.decode 70).min' (by decide) ∈ J →
      ∃ i ∈ ([57, 49, 41, 33, 25, 17, 9, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 629) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 629) (rev := false) (d := 70) (i := 57) (by decide) rfl).mpr
      (show Selector.realizes t A B 70 57 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 631) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 631) (rev := false) (d := 70) (i := 49) (by decide) rfl).mpr
      (show Selector.realizes t A B 70 49 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 633) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 633) (rev := false) (d := 70) (i := 41) (by decide) rfl).mpr
      (show Selector.realizes t A B 70 41 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 635) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 635) (rev := false) (d := 70) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t A B 70 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 637) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 637) (rev := false) (d := 70) (i := 25) (by decide) rfl).mpr
      (show Selector.realizes t A B 70 25 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 639) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 639) (rev := false) (d := 70) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t A B 70 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 641) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 641) (rev := false) (d := 70) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t A B 70 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 643) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 643) (rev := false) (d := 70) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 70 1 from ⟨z,hi⟩)

theorem row18879 (agree : Realizes G t 35616) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [630, 632, 634, 636, 638, 640, 642, 644] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 70, ∀ j ∉ Joint.decode 70, Census.bit 35616 i j = true →
      (49 : Nat).testBit i.val ≠ (49 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 70) :=
    ⟨by decide,fun i => (49 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 70).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 70 →
      (univ \ Joint.decode 70).min' (by decide) ∈ J →
      ∃ i ∈ ([57, 49, 41, 33, 25, 17, 9, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 630) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 630) (rev := true) (d := 70) (i := 57) (by decide) rfl).mpr
      (show Selector.realizes t B A 70 57 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 632) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 632) (rev := true) (d := 70) (i := 49) (by decide) rfl).mpr
      (show Selector.realizes t B A 70 49 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 634) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 634) (rev := true) (d := 70) (i := 41) (by decide) rfl).mpr
      (show Selector.realizes t B A 70 41 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 636) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 636) (rev := true) (d := 70) (i := 33) (by decide) rfl).mpr
      (show Selector.realizes t B A 70 33 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 638) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 638) (rev := true) (d := 70) (i := 25) (by decide) rfl).mpr
      (show Selector.realizes t B A 70 25 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 640) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 640) (rev := true) (d := 70) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t B A 70 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 642) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 642) (rev := true) (d := 70) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t B A 70 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 644) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 644) (rev := true) (d := 70) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t B A 70 1 from ⟨z,hi⟩)

theorem row25324 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 709 → positive (val t A B rest) [329] := by
  intro hv
  have hr : Selector.realizes t A B 49 78 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 709) (rev := false) (d := 49) (i := 78) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 49 70 49 = [329] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row25325 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 710 → positive (val t A B rest) [95] := by
  intro hv
  have hr : Selector.realizes t B A 49 78 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 710) (rev := true) (d := 49) (i := 78) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 49 70 49 = [95] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row25327 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 710 → positive (val t A B rest) [149] := by
  intro hv
  have hr : Selector.realizes t B A 49 78 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 710) (rev := true) (d := 49) (i := 78) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 49 74 49 = [149] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row25329 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 710 → positive (val t A B rest) [176] := by
  intro hv
  have hr : Selector.realizes t B A 49 78 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 710) (rev := true) (d := 49) (i := 78) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 49 66 49 = [176] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row25331 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 710 → positive (val t A B rest) [96, 97] := by
  intro hv
  have hr : Selector.realizes t B A 49 78 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 710) (rev := true) (d := 49) (i := 78) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 49 6 49 = [96, 97] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row25334 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 709 → positive (val t A B rest) [319, 339] := by
  intro hv
  have hr : Selector.realizes t A B 49 78 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 709) (rev := false) (d := 49) (i := 78) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 49 70 33 = [319, 339] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row25338 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 709 → positive (val t A B rest) [384, 385] := by
  intro hv
  have hr : Selector.realizes t A B 49 78 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 709) (rev := false) (d := 49) (i := 78) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 49 10 49 = [384, 385] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row25339 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 710 → positive (val t A B rest) [150, 151] := by
  intro hv
  have hr : Selector.realizes t B A 49 78 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 710) (rev := true) (d := 49) (i := 78) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 49 10 49 = [150, 151] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row25342 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 709 → positive (val t A B rest) [282, 393] := by
  intro hv
  have hr : Selector.realizes t A B 49 78 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 709) (rev := false) (d := 49) (i := 78) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 49 74 33 = [282, 393] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row25347 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 710 → positive (val t A B rest) [150, 177] := by
  intro hv
  have hr : Selector.realizes t B A 49 78 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 710) (rev := true) (d := 49) (i := 78) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 49 68 49 = [150, 177] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row25348 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 709 → positive (val t A B rest) [330, 412] := by
  intro hv
  have hr : Selector.realizes t A B 49 78 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 709) (rev := false) (d := 49) (i := 78) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 49 72 49 = [330, 412] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row25349 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 710 → positive (val t A B rest) [96, 178] := by
  intro hv
  have hr : Selector.realizes t B A 49 78 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 710) (rev := true) (d := 49) (i := 78) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 49 72 49 = [96, 178] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row25355 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 710 → positive (val t A B rest) [97, 151, 179] := by
  intro hv
  have hr : Selector.realizes t B A 49 78 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 710) (rev := true) (d := 49) (i := 78) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 49 64 49 = [97, 151, 179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row25357 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 710 → positive (val t A B rest) [177, 178, 179] := by
  intro hv
  have hr : Selector.realizes t B A 49 78 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 710) (rev := true) (d := 49) (i := 78) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 49 2 49 = [177, 178, 179] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row25480 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 711 → positive (val t A B rest) [282] := by
  intro hv
  have hr : Selector.realizes t A B 49 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 711) (rev := false) (d := 49) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 234 123 53 74 37 = [282] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row25481 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 712 → positive (val t A B rest) [48] := by
  intro hv
  have hr : Selector.realizes t B A 49 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 712) (rev := true) (d := 49) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 53 74 37 = [48] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row25482 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 711 → positive (val t A B rest) [292] := by
  intro hv
  have hr : Selector.realizes t A B 49 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 711) (rev := false) (d := 49) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 234 123 53 82 37 = [292] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row25483 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 712 → positive (val t A B rest) [58] := by
  intro hv
  have hr : Selector.realizes t B A 49 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 712) (rev := true) (d := 49) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 53 82 37 = [58] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row25485 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 712 → positive (val t A B rest) [68] := by
  intro hv
  have hr : Selector.realizes t B A 49 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 712) (rev := true) (d := 49) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 53 66 37 = [68] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row25491 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 712 → positive (val t A B rest) [49, 50] := by
  intro hv
  have hr : Selector.realizes t B A 49 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 712) (rev := true) (d := 49) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 53 10 37 = [49, 50] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row25501 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 712 → positive (val t A B rest) [49, 70] := by
  intro hv
  have hr : Selector.realizes t B A 49 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 712) (rev := true) (d := 49) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 53 80 37 = [49, 70] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row25502 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 711 → positive (val t A B rest) [384, 385] := by
  intro hv
  have hr : Selector.realizes t A B 49 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 711) (rev := false) (d := 49) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 234 123 53 10 49 = [384, 385] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row25510 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 711 → positive (val t A B rest) [329, 410] := by
  intro hv
  have hr : Selector.realizes t A B 49 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 711) (rev := false) (d := 49) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 234 123 53 66 49 = [329, 410] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row25512 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 711 → positive (val t A B rest) [330, 412] := by
  intro hv
  have hr : Selector.realizes t A B 49 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 711) (rev := false) (d := 49) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 234 123 53 72 49 = [330, 412] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row25515 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 712 → positive (val t A B rest) [122, 193] := by
  intro hv
  have hr : Selector.realizes t B A 49 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 712) (rev := true) (d := 49) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 53 82 33 = [122, 193] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row25525 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 712 → positive (val t A B rest) [50, 60, 71] := by
  intro hv
  have hr : Selector.realizes t B A 49 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 712) (rev := true) (d := 49) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 53 64 37 = [50, 60, 71] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row25531 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 712 → positive (val t A B rest) [5, 52, 78] := by
  intro hv
  have hr : Selector.realizes t B A 49 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 712) (rev := true) (d := 49) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 53 112 5 = [5, 52, 78] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row25699 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 714 → positive (val t A B rest) [85] := by
  intro hv
  have hr : Selector.realizes t B A 49 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 714) (rev := true) (d := 49) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 57 70 41 = [85] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row25700 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 713 → positive (val t A B rest) [329] := by
  intro hv
  have hr : Selector.realizes t A B 49 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 713) (rev := false) (d := 49) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 234 119 57 70 49 = [329] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row25703 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 714 → positive (val t A B rest) [105] := by
  intro hv
  have hr : Selector.realizes t B A 49 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 714) (rev := true) (d := 49) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 57 70 33 = [105] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row25704 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 713 → positive (val t A B rest) [356] := by
  intro hv
  have hr : Selector.realizes t A B 49 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 713) (rev := false) (d := 49) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 234 119 57 82 41 = [356] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row25705 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 714 → positive (val t A B rest) [122] := by
  intro hv
  have hr : Selector.realizes t B A 49 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 714) (rev := true) (d := 49) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 57 82 41 = [122] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row25707 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 714 → positive (val t A B rest) [132] := by
  intro hv
  have hr : Selector.realizes t B A 49 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 714) (rev := true) (d := 49) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 57 66 41 = [132] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row25711 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 714 → positive (val t A B rest) [88, 91] := by
  intro hv
  have hr : Selector.realizes t B A 49 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 714) (rev := true) (d := 49) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 57 70 9 = [88, 91] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row25721 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 714 → positive (val t A B rest) [123, 124] := by
  intro hv
  have hr : Selector.realizes t B A 49 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 714) (rev := true) (d := 49) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 57 18 41 = [123, 124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row25725 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 714 → positive (val t A B rest) [123, 133] := by
  intro hv
  have hr : Selector.realizes t B A 49 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 714) (rev := true) (d := 49) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 57 68 41 = [123, 133] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row25727 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 714 → positive (val t A B rest) [86, 134] := by
  intro hv
  have hr : Selector.realizes t B A 49 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 714) (rev := true) (d := 49) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 57 80 41 = [86, 134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row25736 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 713 → positive (val t A B rest) [235, 236, 237] := by
  intro hv
  have hr : Selector.realizes t A B 49 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 713) (rev := false) (d := 49) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 234 119 57 7 40 = [235, 236, 237] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row25739 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 714 → positive (val t A B rest) [4, 5, 6] := by
  intro hv
  have hr : Selector.realizes t B A 49 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 714) (rev := true) (d := 49) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 57 7 48 = [4, 5, 6] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row25745 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 714 → positive (val t A B rest) [91, 101, 117] := by
  intro hv
  have hr : Selector.realizes t B A 49 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 714) (rev := true) (d := 49) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 57 70 32 = [91, 101, 117] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row25751 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 714 → positive (val t A B rest) [133, 134, 135] := by
  intro hv
  have hr : Selector.realizes t B A 49 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 714) (rev := true) (d := 49) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 57 2 41 = [133, 134, 135] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row25754 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 713 → positive (val t A B rest) [249, 323, 376] := by
  intro hv
  have hr : Selector.realizes t A B 49 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 713) (rev := false) (d := 49) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 234 119 57 112 9 = [249, 323, 376] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row25755 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 714 → positive (val t A B rest) [15, 89, 142] := by
  intro hv
  have hr : Selector.realizes t B A 49 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 714) (rev := true) (d := 49) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 57 112 9 = [15, 89, 142] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row25916 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 715 → positive (val t A B rest) [292] := by
  intro hv
  have hr : Selector.realizes t A B 49 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 715) (rev := false) (d := 49) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 234 115 61 82 37 = [292] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row25917 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 716 → positive (val t A B rest) [58] := by
  intro hv
  have hr : Selector.realizes t B A 49 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 716) (rev := true) (d := 49) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 61 82 37 = [58] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row25918 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 715 → positive (val t A B rest) [356] := by
  intro hv
  have hr : Selector.realizes t A B 49 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 715) (rev := false) (d := 49) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 234 115 61 82 41 = [356] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row25919 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 716 → positive (val t A B rest) [122] := by
  intro hv
  have hr : Selector.realizes t B A 49 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 716) (rev := true) (d := 49) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 61 82 41 = [122] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row25921 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 716 → positive (val t A B rest) [193] := by
  intro hv
  have hr : Selector.realizes t B A 49 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 716) (rev := true) (d := 49) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 61 82 33 = [193] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row25929 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 716 → positive (val t A B rest) [49, 70] := by
  intro hv
  have hr : Selector.realizes t B A 49 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 716) (rev := true) (d := 49) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 61 80 37 = [49, 70] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row25931 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 716 → positive (val t A B rest) [123, 124] := by
  intro hv
  have hr : Selector.realizes t B A 49 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 716) (rev := true) (d := 49) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 61 18 41 = [123, 124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row25934 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 715 → positive (val t A B rest) [319, 366] := by
  intro hv
  have hr : Selector.realizes t A B 49 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 715) (rev := false) (d := 49) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 234 115 61 66 41 = [319, 366] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row25935 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 716 → positive (val t A B rest) [85, 132] := by
  intro hv
  have hr : Selector.realizes t B A 49 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 716) (rev := true) (d := 49) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 61 66 41 = [85, 132] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row25937 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 716 → positive (val t A B rest) [86, 134] := by
  intro hv
  have hr : Selector.realizes t B A 49 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 716) (rev := true) (d := 49) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 61 80 41 = [86, 134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row25947 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 716 → positive (val t A B rest) [5, 52, 78] := by
  intro hv
  have hr : Selector.realizes t B A 49 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 716) (rev := true) (d := 49) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 61 112 5 = [5, 52, 78] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row25948 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 715 → positive (val t A B rest) [249, 323, 376] := by
  intro hv
  have hr : Selector.realizes t A B 49 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 715) (rev := false) (d := 49) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 234 115 61 112 9 = [249, 323, 376] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row25949 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 716 → positive (val t A B rest) [15, 89, 142] := by
  intro hv
  have hr : Selector.realizes t B A 49 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 716) (rev := true) (d := 49) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 115 61 112 9 = [15, 89, 142] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row25950 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 715 → positive (val t A B rest) [329, 383, 410] := by
  intro hv
  have hr : Selector.realizes t A B 49 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 715) (rev := false) (d := 49) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 234 115 61 66 49 = [329, 383, 410] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row26108 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 717 → positive (val t A B rest) [239] := by
  intro hv
  have hr : Selector.realizes t A B 49 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 717) (rev := false) (d := 49) (i := 14) (by decide) rfl).mp hv
  have h : rowsFast raw 234 63 113 7 112 = [239] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row26109 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 718 → positive (val t A B rest) [5] := by
  intro hv
  have hr : Selector.realizes t B A 49 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 718) (rev := true) (d := 49) (i := 14) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 113 7 112 = [5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row26110 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 717 → positive (val t A B rest) [249] := by
  intro hv
  have hr : Selector.realizes t A B 49 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 717) (rev := false) (d := 49) (i := 14) (by decide) rfl).mp hv
  have h : rowsFast raw 234 63 113 11 112 = [249] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row26111 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 718 → positive (val t A B rest) [15] := by
  intro hv
  have hr : Selector.realizes t B A 49 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 718) (rev := true) (d := 49) (i := 14) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 113 11 112 = [15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row26113 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 718 → positive (val t A B rest) [41] := by
  intro hv
  have hr : Selector.realizes t B A 49 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 718) (rev := true) (d := 49) (i := 14) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 113 3 112 = [41] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row26118 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 717 → positive (val t A B rest) [235, 243] := by
  intro hv
  have hr : Selector.realizes t A B 49 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 717) (rev := false) (d := 49) (i := 14) (by decide) rfl).mp hv
  have h : rowsFast raw 234 63 113 7 96 = [235, 243] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row26125 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 718 → positive (val t A B rest) [11, 19] := by
  intro hv
  have hr : Selector.realizes t B A 49 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 718) (rev := true) (d := 49) (i := 14) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 113 11 96 = [11, 19] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row26128 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 717 → positive (val t A B rest) [323, 349] := by
  intro hv
  have hr : Selector.realizes t A B 49 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 717) (rev := false) (d := 49) (i := 14) (by decide) rfl).mp hv
  have h : rowsFast raw 234 63 113 6 112 = [323, 349] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row26130 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 717 → positive (val t A B rest) [323, 376] := by
  intro hv
  have hr : Selector.realizes t A B 49 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 717) (rev := false) (d := 49) (i := 14) (by decide) rfl).mp hv
  have h : rowsFast raw 234 63 113 9 112 = [323, 376] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row26132 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 717 → positive (val t A B rest) [286, 403] := by
  intro hv
  have hr : Selector.realizes t A B 49 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 717) (rev := false) (d := 49) (i := 14) (by decide) rfl).mp hv
  have h : rowsFast raw 234 63 113 10 112 = [286, 403] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row26144 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 717 → positive (val t A B rest) [329, 330, 331] := by
  intro hv
  have hr : Selector.realizes t A B 49 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 717) (rev := false) (d := 49) (i := 14) (by decide) rfl).mp hv
  have h : rowsFast raw 234 63 113 6 49 = [329, 330, 331] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row26148 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 717 → positive (val t A B rest) [383, 384, 385] := by
  intro hv
  have hr : Selector.realizes t A B 49 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 717) (rev := false) (d := 49) (i := 14) (by decide) rfl).mp hv
  have h : rowsFast raw 234 63 113 10 49 = [383, 384, 385] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row26154 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 717 → positive (val t A B rest) [410, 411, 412, 413] := by
  intro hv
  have hr : Selector.realizes t A B 49 14 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 717) (rev := false) (d := 49) (i := 14) (by decide) rfl).mp hv
  have h : rowsFast raw 234 63 113 2 49 = [410, 411, 412, 413] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row26298 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 719 → positive (val t A B rest) [245] := by
  intro hv
  have hr : Selector.realizes t A B 49 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 719) (rev := false) (d := 49) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 234 59 117 11 100 = [245] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row26299 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 720 → positive (val t A B rest) [11] := by
  intro hv
  have hr : Selector.realizes t B A 49 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 720) (rev := true) (d := 49) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 117 11 100 = [11] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row26300 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 719 → positive (val t A B rest) [249] := by
  intro hv
  have hr : Selector.realizes t A B 49 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 719) (rev := false) (d := 49) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 234 59 117 11 112 = [249] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row26301 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 720 → positive (val t A B rest) [15] := by
  intro hv
  have hr : Selector.realizes t B A 49 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 720) (rev := true) (d := 49) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 117 11 112 = [15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row26303 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 720 → positive (val t A B rest) [19] := by
  intro hv
  have hr : Selector.realizes t B A 49 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 720) (rev := true) (d := 49) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 117 11 96 = [19] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row26323 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 720 → positive (val t A B rest) [5, 41] := by
  intro hv
  have hr : Selector.realizes t B A 49 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 720) (rev := true) (d := 49) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 117 3 112 = [5, 41] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row26326 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 719 → positive (val t A B rest) [323, 376] := by
  intro hv
  have hr : Selector.realizes t A B 49 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 719) (rev := false) (d := 49) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 234 59 117 9 112 = [323, 376] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row26328 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 719 → positive (val t A B rest) [387, 398] := by
  intro hv
  have hr : Selector.realizes t A B 49 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 719) (rev := false) (d := 49) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 234 59 117 10 100 = [387, 398] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row26330 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 719 → positive (val t A B rest) [286, 403] := by
  intro hv
  have hr : Selector.realizes t A B 49 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 719) (rev := false) (d := 49) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 234 59 117 10 112 = [286, 403] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row26350 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 719 → positive (val t A B rest) [320, 356, 368] := by
  intro hv
  have hr : Selector.realizes t A B 49 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 719) (rev := false) (d := 49) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 234 59 117 41 80 = [320, 356, 368] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row26354 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 719 → positive (val t A B rest) [383, 384, 385] := by
  intro hv
  have hr : Selector.realizes t A B 49 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 719) (rev := false) (d := 49) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 234 59 117 10 49 = [383, 384, 385] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row26358 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 719 → positive (val t A B rest) [329, 384, 411] := by
  intro hv
  have hr : Selector.realizes t A B 49 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 719) (rev := false) (d := 49) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 234 59 117 49 68 = [329, 384, 411] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row26368 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 719 → positive (val t A B rest) [321, 358, 366, 369] := by
  intro hv
  have hr : Selector.realizes t A B 49 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 719) (rev := false) (d := 49) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 234 59 117 41 64 = [321, 358, 366, 369] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row26534 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 721 → positive (val t A B rest) [235] := by
  intro hv
  have hr : Selector.realizes t A B 49 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 721) (rev := false) (d := 49) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 234 55 121 7 104 = [235] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row26535 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 722 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 49 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 722) (rev := true) (d := 49) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 121 7 104 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row26536 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 721 → positive (val t A B rest) [239] := by
  intro hv
  have hr : Selector.realizes t A B 49 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 721) (rev := false) (d := 49) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 234 55 121 7 112 = [239] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row26537 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 722 → positive (val t A B rest) [5] := by
  intro hv
  have hr : Selector.realizes t B A 49 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 722) (rev := true) (d := 49) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 121 7 112 = [5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row26541 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 722 → positive (val t A B rest) [25] := by
  intro hv
  have hr : Selector.realizes t B A 49 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 722) (rev := true) (d := 49) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 121 19 104 = [25] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row26543 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 722 → positive (val t A B rest) [36] := by
  intro hv
  have hr : Selector.realizes t B A 49 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 722) (rev := true) (d := 49) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 121 3 104 = [36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row26544 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 721 → positive (val t A B rest) [236, 237] := by
  intro hv
  have hr : Selector.realizes t A B 49 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 721) (rev := false) (d := 49) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 234 55 121 7 40 = [236, 237] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row26550 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 721 → positive (val t A B rest) [236, 242] := by
  intro hv
  have hr : Selector.realizes t A B 49 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 721) (rev := false) (d := 49) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 234 55 121 7 80 = [236, 242] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row26572 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 721 → positive (val t A B rest) [237, 240, 244] := by
  intro hv
  have hr : Selector.realizes t A B 49 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 721) (rev := false) (d := 49) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 234 55 121 7 64 = [237, 240, 244] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row26588 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 721 → positive (val t A B rest) [329, 330, 331] := by
  intro hv
  have hr : Selector.realizes t A B 49 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 721) (rev := false) (d := 49) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 234 55 121 6 49 = [329, 330, 331] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row26594 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 721 → positive (val t A B rest) [330, 383, 412] := by
  intro hv
  have hr : Selector.realizes t A B 49 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 721) (rev := false) (d := 49) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 234 55 121 49 72 = [330, 383, 412] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row26770 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 723 → positive (val t A B rest) [255] := by
  intro hv
  have hr : Selector.realizes t A B 49 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 723) (rev := false) (d := 49) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 234 51 125 19 100 = [255] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row26771 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 724 → positive (val t A B rest) [21] := by
  intro hv
  have hr : Selector.realizes t B A 49 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 724) (rev := true) (d := 49) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 51 125 19 100 = [21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row26773 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 724 → positive (val t A B rest) [25] := by
  intro hv
  have hr : Selector.realizes t B A 49 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 724) (rev := true) (d := 49) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 51 125 19 104 = [25] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row26775 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 724 → positive (val t A B rest) [29] := by
  intro hv
  have hr : Selector.realizes t B A 49 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 724) (rev := true) (d := 49) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 51 125 19 96 = [29] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row26784 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 723 → positive (val t A B rest) [245, 265] := by
  intro hv
  have hr : Selector.realizes t A B 49 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 723) (rev := false) (d := 49) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 234 51 125 3 100 = [245, 265] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row26785 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 724 → positive (val t A B rest) [11, 31] := by
  intro hv
  have hr : Selector.realizes t B A 49 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 724) (rev := true) (d := 49) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 51 125 3 100 = [11, 31] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row26788 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 723 → positive (val t A B rest) [387, 415] := by
  intro hv
  have hr : Selector.realizes t A B 49 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 723) (rev := false) (d := 49) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 234 51 125 17 100 = [387, 415] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row26789 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 724 → positive (val t A B rest) [153, 181] := by
  intro hv
  have hr : Selector.realizes t B A 49 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 724) (rev := true) (d := 49) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 51 125 17 100 = [153, 181] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row26801 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 724 → positive (val t A B rest) [5, 15, 41] := by
  intro hv
  have hr : Selector.realizes t B A 49 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 724) (rev := true) (d := 49) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 51 125 3 112 = [5, 15, 41] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row26804 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 723 → positive (val t A B rest) [292, 293, 294] := by
  intro hv
  have hr : Selector.realizes t A B 49 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 723) (rev := false) (d := 49) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 234 51 125 18 37 = [292, 293, 294] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row26806 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 723 → positive (val t A B rest) [356, 357, 358] := by
  intro hv
  have hr : Selector.realizes t A B 49 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 723) (rev := false) (d := 49) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 234 51 125 18 41 = [356, 357, 358] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row26808 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 723 → positive (val t A B rest) [329, 384, 411] := by
  intro hv
  have hr : Selector.realizes t A B 49 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 723) (rev := false) (d := 49) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 234 51 125 49 68 = [329, 384, 411] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row26810 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 723 → positive (val t A B rest) [330, 383, 412] := by
  intro hv
  have hr : Selector.realizes t A B 49 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 723) (rev := false) (d := 49) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 234 51 125 49 72 = [330, 383, 412] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row26816 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 723 → positive (val t A B rest) [331, 385, 410, 413] := by
  intro hv
  have hr : Selector.realizes t A B 49 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 723) (rev := false) (d := 49) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 234 51 125 49 64 = [331, 385, 410, 413] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row26960 (agree : Realizes G t 35616) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [709, 711, 713, 715, 717, 719, 721, 723] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 49, ∀ j ∉ Joint.decode 49, Census.bit 35616 i j = true →
      (74 : Nat).testBit i.val ≠ (74 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 49) :=
    ⟨by decide,fun i => (74 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 49).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 49 →
      (univ \ Joint.decode 49).min' (by decide) ∈ J →
      ∃ i ∈ ([78, 74, 70, 66, 14, 10, 6, 2] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 709) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 709) (rev := false) (d := 49) (i := 78) (by decide) rfl).mpr
      (show Selector.realizes t A B 49 78 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 711) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 711) (rev := false) (d := 49) (i := 74) (by decide) rfl).mpr
      (show Selector.realizes t A B 49 74 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 713) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 713) (rev := false) (d := 49) (i := 70) (by decide) rfl).mpr
      (show Selector.realizes t A B 49 70 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 715) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 715) (rev := false) (d := 49) (i := 66) (by decide) rfl).mpr
      (show Selector.realizes t A B 49 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 717) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 717) (rev := false) (d := 49) (i := 14) (by decide) rfl).mpr
      (show Selector.realizes t A B 49 14 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 719) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 719) (rev := false) (d := 49) (i := 10) (by decide) rfl).mpr
      (show Selector.realizes t A B 49 10 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 721) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 721) (rev := false) (d := 49) (i := 6) (by decide) rfl).mpr
      (show Selector.realizes t A B 49 6 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 723) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 723) (rev := false) (d := 49) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t A B 49 2 from ⟨z,hi⟩)

theorem row26961 (agree : Realizes G t 35616) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [710, 712, 714, 716, 718, 720, 722, 724] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 49, ∀ j ∉ Joint.decode 49, Census.bit 35616 i j = true →
      (74 : Nat).testBit i.val ≠ (74 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 49) :=
    ⟨by decide,fun i => (74 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 49).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 49 →
      (univ \ Joint.decode 49).min' (by decide) ∈ J →
      ∃ i ∈ ([78, 74, 70, 66, 14, 10, 6, 2] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 710) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 710) (rev := true) (d := 49) (i := 78) (by decide) rfl).mpr
      (show Selector.realizes t B A 49 78 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 712) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 712) (rev := true) (d := 49) (i := 74) (by decide) rfl).mpr
      (show Selector.realizes t B A 49 74 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 714) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 714) (rev := true) (d := 49) (i := 70) (by decide) rfl).mpr
      (show Selector.realizes t B A 49 70 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 716) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 716) (rev := true) (d := 49) (i := 66) (by decide) rfl).mpr
      (show Selector.realizes t B A 49 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 718) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 718) (rev := true) (d := 49) (i := 14) (by decide) rfl).mpr
      (show Selector.realizes t B A 49 14 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 720) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 720) (rev := true) (d := 49) (i := 10) (by decide) rfl).mpr
      (show Selector.realizes t B A 49 10 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 722) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 722) (rev := true) (d := 49) (i := 6) (by decide) rfl).mpr
      (show Selector.realizes t B A 49 6 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 724) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 724) (rev := true) (d := 49) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t B A 49 2 from ⟨z,hi⟩)

theorem row26962 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 725 → positive (val t A B rest) [235, 236, 237] := by
  intro hv
  have hr : Selector.realizes t A B 44 83 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 725) (rev := false) (d := 44) (i := 83) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 44 7 40 = [235, 236, 237] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row26970 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 725 → positive (val t A B rest) [319, 332, 343] := by
  intro hv
  have hr : Selector.realizes t A B 44 83 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 725) (rev := false) (d := 44) (i := 83) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 44 70 40 = [319, 332, 343] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row27102 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 727 → positive (val t A B rest) [319, 320, 321] := by
  intro hv
  have hr : Selector.realizes t A B 44 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 727) (rev := false) (d := 44) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 234 125 46 41 6 = [319, 320, 321] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row27114 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 727 → positive (val t A B rest) [249, 286, 403] := by
  intro hv
  have hr : Selector.realizes t A B 44 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 727) (rev := false) (d := 44) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 234 125 46 112 10 = [249, 286, 403] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row27288 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 729 → positive (val t A B rest) [235, 236, 237] := by
  intro hv
  have hr : Selector.realizes t A B 44 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 729) (rev := false) (d := 44) (i := 67) (by decide) rfl).mp hv
  have h : rowsFast raw 234 111 60 7 40 = [235, 236, 237] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row27296 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 729 → positive (val t A B rest) [319, 332, 343] := by
  intro hv
  have hr : Selector.realizes t A B 44 67 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 729) (rev := false) (d := 44) (i := 67) (by decide) rfl).mp hv
  have h : rowsFast raw 234 111 60 70 40 = [319, 332, 343] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row27432 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 731 → positive (val t A B rest) [319, 320, 321] := by
  intro hv
  have hr : Selector.realizes t A B 44 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 731) (rev := false) (d := 44) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 234 109 62 41 6 = [319, 320, 321] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row27634 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 733 → positive (val t A B rest) [235] := by
  intro hv
  have hr : Selector.realizes t A B 44 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 733) (rev := false) (d := 44) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 234 63 108 7 104 = [235] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row27684 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 733 → positive (val t A B rest) [296, 437] := by
  intro hv
  have hr : Selector.realizes t A B 44 19 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 733) (rev := false) (d := 44) (i := 19) (by decide) rfl).mp hv
  have h : rowsFast raw 234 63 108 18 104 = [296, 437] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row27850 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 735 → positive (val t A B rest) [319] := by
  intro hv
  have hr : Selector.realizes t A B 44 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 735) (rev := false) (d := 44) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 234 61 110 41 70 = [319] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row27852 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 735 → positive (val t A B rest) [329] := by
  intro hv
  have hr : Selector.realizes t A B 44 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 735) (rev := false) (d := 44) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 234 61 110 49 70 = [329] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row27870 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 735 → positive (val t A B rest) [320, 321] := by
  intro hv
  have hr : Selector.realizes t A B 44 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 735) (rev := false) (d := 44) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 234 61 110 41 6 = [320, 321] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row28080 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 737 → positive (val t A B rest) [249] := by
  intro hv
  have hr : Selector.realizes t A B 44 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 737) (rev := false) (d := 44) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 234 47 124 11 112 = [249] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row28112 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 737 → positive (val t A B rest) [333, 344] := by
  intro hv
  have hr : Selector.realizes t A B 44 3 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 737) (rev := false) (d := 44) (i := 3) (by decide) rfl).mp hv
  have h : rowsFast raw 234 47 124 6 104 = [333, 344] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row28302 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 739 → positive (val t A B rest) [319] := by
  intro hv
  have hr : Selector.realizes t A B 44 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 739) (rev := false) (d := 44) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 234 45 126 41 70 = [319] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row28510 (agree : Realizes G t 35616) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [725, 727, 729, 731, 733, 735, 737, 739] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 44, ∀ j ∉ Joint.decode 44, Census.bit 35616 i j = true →
      (82 : Nat).testBit i.val ≠ (82 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 44) :=
    ⟨by decide,fun i => (82 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 44).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 44 →
      (univ \ Joint.decode 44).min' (by decide) ∈ J →
      ∃ i ∈ ([83, 81, 67, 65, 19, 17, 3, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 725) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 725) (rev := false) (d := 44) (i := 83) (by decide) rfl).mpr
      (show Selector.realizes t A B 44 83 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 727) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 727) (rev := false) (d := 44) (i := 81) (by decide) rfl).mpr
      (show Selector.realizes t A B 44 81 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 729) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 729) (rev := false) (d := 44) (i := 67) (by decide) rfl).mpr
      (show Selector.realizes t A B 44 67 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 731) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 731) (rev := false) (d := 44) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t A B 44 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 733) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 733) (rev := false) (d := 44) (i := 19) (by decide) rfl).mpr
      (show Selector.realizes t A B 44 19 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 735) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 735) (rev := false) (d := 44) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t A B 44 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 737) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 737) (rev := false) (d := 44) (i := 3) (by decide) rfl).mpr
      (show Selector.realizes t A B 44 3 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 739) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 739) (rev := false) (d := 44) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 44 1 from ⟨z,hi⟩)

theorem row28512 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 741 → positive (val t A B rest) [235, 236, 237] := by
  intro hv
  have hr : Selector.realizes t A B 42 85 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 741) (rev := false) (d := 42) (i := 85) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 42 7 40 = [235, 236, 237] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row28518 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 741 → positive (val t A B rest) [319, 332, 343] := by
  intro hv
  have hr : Selector.realizes t A B 42 85 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 741) (rev := false) (d := 42) (i := 85) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 42 70 40 = [319, 332, 343] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row28656 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 743 → positive (val t A B rest) [319, 320, 321] := by
  intro hv
  have hr : Selector.realizes t A B 42 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 743) (rev := false) (d := 42) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 234 123 46 41 6 = [319, 320, 321] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row28856 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 745 → positive (val t A B rest) [235, 236, 237] := by
  intro hv
  have hr : Selector.realizes t A B 42 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 745) (rev := false) (d := 42) (i := 69) (by decide) rfl).mp hv
  have h : rowsFast raw 234 111 58 7 40 = [235, 236, 237] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row28870 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 745 → positive (val t A B rest) [356, 357, 358] := by
  intro hv
  have hr : Selector.realizes t A B 42 69 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 745) (rev := false) (d := 42) (i := 69) (by decide) rfl).mp hv
  have h : rowsFast raw 234 111 58 41 18 = [356, 357, 358] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row29066 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 747 → positive (val t A B rest) [319, 320, 321] := by
  intro hv
  have hr : Selector.realizes t A B 42 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 747) (rev := false) (d := 42) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 234 107 62 41 6 = [319, 320, 321] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row29070 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 747 → positive (val t A B rest) [356, 357, 358] := by
  intro hv
  have hr : Selector.realizes t A B 42 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 747) (rev := false) (d := 42) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 234 107 62 41 18 = [356, 357, 358] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row29262 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 749 → positive (val t A B rest) [235] := by
  intro hv
  have hr : Selector.realizes t A B 42 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 749) (rev := false) (d := 42) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 234 63 106 7 104 = [235] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row29268 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 749 → positive (val t A B rest) [282] := by
  intro hv
  have hr : Selector.realizes t A B 42 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 749) (rev := false) (d := 42) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 234 63 106 37 74 = [282] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row29306 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 749 → positive (val t A B rest) [329, 410] := by
  intro hv
  have hr : Selector.realizes t A B 42 21 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 749) (rev := false) (d := 42) (i := 21) (by decide) rfl).mp hv
  have h : rowsFast raw 234 63 106 49 66 = [329, 410] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row29474 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 751 → positive (val t A B rest) [319] := by
  intro hv
  have hr : Selector.realizes t A B 42 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 751) (rev := false) (d := 42) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 234 59 110 41 70 = [319] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row29500 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 751 → positive (val t A B rest) [320, 321] := by
  intro hv
  have hr : Selector.realizes t A B 42 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 751) (rev := false) (d := 42) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 234 59 110 41 6 = [320, 321] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row29722 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 753 → positive (val t A B rest) [235] := by
  intro hv
  have hr : Selector.realizes t A B 42 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 753) (rev := false) (d := 42) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 234 47 122 7 104 = [235] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row29732 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 753 → positive (val t A B rest) [282] := by
  intro hv
  have hr : Selector.realizes t A B 42 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 753) (rev := false) (d := 42) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 234 47 122 37 74 = [282] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row29734 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 753 → positive (val t A B rest) [292] := by
  intro hv
  have hr : Selector.realizes t A B 42 5 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 753) (rev := false) (d := 42) (i := 5) (by decide) rfl).mp hv
  have h : rowsFast raw 234 47 122 37 82 = [292] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row30004 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 755 → positive (val t A B rest) [320, 321] := by
  intro hv
  have hr : Selector.realizes t A B 42 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 755) (rev := false) (d := 42) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 234 43 126 41 6 = [320, 321] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row30028 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 755 → positive (val t A B rest) [292, 427] := by
  intro hv
  have hr : Selector.realizes t A B 42 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 755) (rev := false) (d := 42) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 234 43 126 33 82 = [292, 427] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row30182 (agree : Realizes G t 35616) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [741, 743, 745, 747, 749, 751, 753, 755] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 42, ∀ j ∉ Joint.decode 42, Census.bit 35616 i j = true →
      (80 : Nat).testBit i.val ≠ (80 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 42) :=
    ⟨by decide,fun i => (80 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 42).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 42 →
      (univ \ Joint.decode 42).min' (by decide) ∈ J →
      ∃ i ∈ ([85, 81, 69, 65, 21, 17, 5, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 741) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 741) (rev := false) (d := 42) (i := 85) (by decide) rfl).mpr
      (show Selector.realizes t A B 42 85 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 743) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 743) (rev := false) (d := 42) (i := 81) (by decide) rfl).mpr
      (show Selector.realizes t A B 42 81 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 745) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 745) (rev := false) (d := 42) (i := 69) (by decide) rfl).mpr
      (show Selector.realizes t A B 42 69 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 747) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 747) (rev := false) (d := 42) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t A B 42 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 749) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 749) (rev := false) (d := 42) (i := 21) (by decide) rfl).mpr
      (show Selector.realizes t A B 42 21 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 751) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 751) (rev := false) (d := 42) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t A B 42 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 753) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 753) (rev := false) (d := 42) (i := 5) (by decide) rfl).mpr
      (show Selector.realizes t A B 42 5 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 755) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 755) (rev := false) (d := 42) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 42 1 from ⟨z,hi⟩)

theorem row30191 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 758 → positive (val t A B rest) [86, 87] := by
  intro hv
  have hr : Selector.realizes t B A 41 86 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 758) (rev := true) (d := 41) (i := 86) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 41 6 41 = [86, 87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row30193 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 758 → positive (val t A B rest) [88, 91] := by
  intro hv
  have hr : Selector.realizes t B A 41 86 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 758) (rev := true) (d := 41) (i := 86) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 41 70 9 = [88, 91] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row30198 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 757 → positive (val t A B rest) [357, 358] := by
  intro hv
  have hr : Selector.realizes t A B 41 86 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 757) (rev := false) (d := 41) (i := 86) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 41 18 41 = [357, 358] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row30199 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 758 → positive (val t A B rest) [123, 124] := by
  intro hv
  have hr : Selector.realizes t B A 41 86 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 758) (rev := true) (d := 41) (i := 86) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 41 18 41 = [123, 124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row30203 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 758 → positive (val t A B rest) [123, 133] := by
  intro hv
  have hr : Selector.realizes t B A 41 86 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 758) (rev := true) (d := 41) (i := 86) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 41 68 41 = [123, 133] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row30205 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 758 → positive (val t A B rest) [86, 134] := by
  intro hv
  have hr : Selector.realizes t B A 41 86 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 758) (rev := true) (d := 41) (i := 86) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 41 80 41 = [86, 134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row30206 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 757 → positive (val t A B rest) [292, 427] := by
  intro hv
  have hr : Selector.realizes t A B 41 86 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 757) (rev := false) (d := 41) (i := 86) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 41 82 33 = [292, 427] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row30210 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 757 → positive (val t A B rest) [235, 236, 237] := by
  intro hv
  have hr : Selector.realizes t A B 41 86 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 757) (rev := false) (d := 41) (i := 86) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 41 7 40 = [235, 236, 237] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row30224 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 757 → positive (val t A B rest) [282, 383, 393] := by
  intro hv
  have hr : Selector.realizes t A B 41 86 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 757) (rev := false) (d := 41) (i := 86) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 41 74 33 = [282, 383, 393] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row30340 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 759 → positive (val t A B rest) [282] := by
  intro hv
  have hr : Selector.realizes t A B 41 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 759) (rev := false) (d := 41) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 234 123 45 74 37 = [282] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row30342 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 759 → positive (val t A B rest) [292] := by
  intro hv
  have hr : Selector.realizes t A B 41 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 759) (rev := false) (d := 41) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 234 123 45 82 37 = [292] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row30343 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 760 → positive (val t A B rest) [58] := by
  intro hv
  have hr : Selector.realizes t B A 41 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 760) (rev := true) (d := 41) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 45 82 37 = [58] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row30362 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 759 → positive (val t A B rest) [357, 358] := by
  intro hv
  have hr : Selector.realizes t A B 41 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 759) (rev := false) (d := 41) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 234 123 45 18 41 = [357, 358] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row30363 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 760 → positive (val t A B rest) [123, 124] := by
  intro hv
  have hr : Selector.realizes t B A 41 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 760) (rev := true) (d := 41) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 45 18 41 = [123, 124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row30369 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 760 → positive (val t A B rest) [86, 134] := by
  intro hv
  have hr : Selector.realizes t B A 41 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 760) (rev := true) (d := 41) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 0 123 45 80 41 = [86, 134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row30558 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 761 → positive (val t A B rest) [319] := by
  intro hv
  have hr : Selector.realizes t A B 41 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 761) (rev := false) (d := 41) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 234 111 57 70 41 = [319] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row30559 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 762 → positive (val t A B rest) [85] := by
  intro hv
  have hr : Selector.realizes t B A 41 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 762) (rev := true) (d := 41) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 57 70 41 = [85] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row30560 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 761 → positive (val t A B rest) [329] := by
  intro hv
  have hr : Selector.realizes t A B 41 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 761) (rev := false) (d := 41) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 234 111 57 70 49 = [329] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row30561 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 762 → positive (val t A B rest) [95] := by
  intro hv
  have hr : Selector.realizes t B A 41 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 762) (rev := true) (d := 41) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 57 70 49 = [95] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row30563 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 762 → positive (val t A B rest) [105] := by
  intro hv
  have hr : Selector.realizes t B A 41 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 762) (rev := true) (d := 41) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 57 70 33 = [105] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row30569 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 762 → positive (val t A B rest) [86, 87] := by
  intro hv
  have hr : Selector.realizes t B A 41 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 762) (rev := true) (d := 41) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 57 6 41 = [86, 87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row30571 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 762 → positive (val t A B rest) [88, 91] := by
  intro hv
  have hr : Selector.realizes t B A 41 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 762) (rev := true) (d := 41) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 57 70 9 = [88, 91] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row30583 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 762 → positive (val t A B rest) [123, 133] := by
  intro hv
  have hr : Selector.realizes t B A 41 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 762) (rev := true) (d := 41) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 57 68 41 = [123, 133] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row30588 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 761 → positive (val t A B rest) [282, 393] := by
  intro hv
  have hr : Selector.realizes t A B 41 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 761) (rev := false) (d := 41) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 234 111 57 74 33 = [282, 393] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row30596 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 761 → positive (val t A B rest) [235, 236, 237] := by
  intro hv
  have hr : Selector.realizes t A B 41 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 761) (rev := false) (d := 41) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 234 111 57 7 40 = [235, 236, 237] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row30599 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 762 → positive (val t A B rest) [4, 5, 6] := by
  intro hv
  have hr : Selector.realizes t B A 41 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 762) (rev := true) (d := 41) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 57 7 48 = [4, 5, 6] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row30605 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 762 → positive (val t A B rest) [91, 101, 117] := by
  intro hv
  have hr : Selector.realizes t B A 41 70 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 762) (rev := true) (d := 41) (i := 70) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 57 70 32 = [91, 101, 117] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row30776 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 763 → positive (val t A B rest) [282] := by
  intro hv
  have hr : Selector.realizes t A B 41 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 763) (rev := false) (d := 41) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 234 107 61 74 37 = [282] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row30777 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 764 → positive (val t A B rest) [48] := by
  intro hv
  have hr : Selector.realizes t B A 41 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 764) (rev := true) (d := 41) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 61 74 37 = [48] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row30783 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 764 → positive (val t A B rest) [49, 50] := by
  intro hv
  have hr : Selector.realizes t B A 41 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 764) (rev := true) (d := 41) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 61 10 37 = [49, 50] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row30808 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 763 → positive (val t A B rest) [319, 356, 366] := by
  intro hv
  have hr : Selector.realizes t A B 41 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 763) (rev := false) (d := 41) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 234 107 61 66 41 = [319, 356, 366] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row30809 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 764 → positive (val t A B rest) [85, 122, 132] := by
  intro hv
  have hr : Selector.realizes t B A 41 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 764) (rev := true) (d := 41) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 0 107 61 66 41 = [85, 122, 132] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row30968 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 765 → positive (val t A B rest) [235] := by
  intro hv
  have hr : Selector.realizes t A B 41 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 765) (rev := false) (d := 41) (i := 22) (by decide) rfl).mp hv
  have h : rowsFast raw 234 63 105 7 104 = [235] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row30971 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 766 → positive (val t A B rest) [25] := by
  intro hv
  have hr : Selector.realizes t B A 41 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 766) (rev := true) (d := 41) (i := 22) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 105 19 104 = [25] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row30972 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 765 → positive (val t A B rest) [270] := by
  intro hv
  have hr : Selector.realizes t A B 41 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 765) (rev := false) (d := 41) (i := 22) (by decide) rfl).mp hv
  have h : rowsFast raw 234 63 105 3 104 = [270] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row30976 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 765 → positive (val t A B rest) [238, 241] := by
  intro hv
  have hr : Selector.realizes t A B 41 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 765) (rev := false) (d := 41) (i := 22) (by decide) rfl).mp hv
  have h : rowsFast raw 234 63 105 7 72 = [238, 241] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row30985 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 766 → positive (val t A B rest) [21, 29] := by
  intro hv
  have hr : Selector.realizes t B A 41 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 766) (rev := true) (d := 41) (i := 22) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 105 19 96 = [21, 29] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row30990 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 765 → positive (val t A B rest) [333, 420] := by
  intro hv
  have hr : Selector.realizes t A B 41 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 765) (rev := false) (d := 41) (i := 22) (by decide) rfl).mp hv
  have h : rowsFast raw 234 63 105 17 104 = [333, 420] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row30994 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 765 → positive (val t A B rest) [245, 249, 253] := by
  intro hv
  have hr : Selector.realizes t A B 41 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 765) (rev := false) (d := 41) (i := 22) (by decide) rfl).mp hv
  have h : rowsFast raw 234 63 105 11 96 = [245, 249, 253] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row31004 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 765 → positive (val t A B rest) [319, 320, 321] := by
  intro hv
  have hr : Selector.realizes t A B 41 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 765) (rev := false) (d := 41) (i := 22) (by decide) rfl).mp hv
  have h : rowsFast raw 234 63 105 6 41 = [319, 320, 321] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row31005 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 766 → positive (val t A B rest) [85, 86, 87] := by
  intro hv
  have hr : Selector.realizes t B A 41 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 766) (rev := true) (d := 41) (i := 22) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 105 6 41 = [85, 86, 87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row31006 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 765 → positive (val t A B rest) [356, 357, 358] := by
  intro hv
  have hr : Selector.realizes t A B 41 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 765) (rev := false) (d := 41) (i := 22) (by decide) rfl).mp hv
  have h : rowsFast raw 234 63 105 18 41 = [356, 357, 358] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row31007 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 766 → positive (val t A B rest) [122, 123, 124] := by
  intro hv
  have hr : Selector.realizes t B A 41 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 766) (rev := true) (d := 41) (i := 22) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 105 18 41 = [122, 123, 124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row31010 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 765 → positive (val t A B rest) [307, 420, 456] := by
  intro hv
  have hr : Selector.realizes t A B 41 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 765) (rev := false) (d := 41) (i := 22) (by decide) rfl).mp hv
  have h : rowsFast raw 234 63 105 2 104 = [307, 420, 456] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row31014 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 765 → positive (val t A B rest) [366, 367, 368, 369] := by
  intro hv
  have hr : Selector.realizes t A B 41 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 765) (rev := false) (d := 41) (i := 22) (by decide) rfl).mp hv
  have h : rowsFast raw 234 63 105 2 41 = [366, 367, 368, 369] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row31015 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 766 → positive (val t A B rest) [132, 133, 134, 135] := by
  intro hv
  have hr : Selector.realizes t B A 41 22 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 766) (rev := true) (d := 41) (i := 22) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 105 2 41 = [132, 133, 134, 135] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row31158 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 767 → positive (val t A B rest) [245] := by
  intro hv
  have hr : Selector.realizes t A B 41 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 767) (rev := false) (d := 41) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 234 59 109 11 100 = [245] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row31159 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 768 → positive (val t A B rest) [11] := by
  intro hv
  have hr : Selector.realizes t B A 41 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 768) (rev := true) (d := 41) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 109 11 100 = [11] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row31160 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 767 → positive (val t A B rest) [255] := by
  intro hv
  have hr : Selector.realizes t A B 41 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 767) (rev := false) (d := 41) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 234 59 109 19 100 = [255] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row31163 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 768 → positive (val t A B rest) [25] := by
  intro hv
  have hr : Selector.realizes t B A 41 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 768) (rev := true) (d := 41) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 109 19 104 = [25] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row31182 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 767 → positive (val t A B rest) [235, 270] := by
  intro hv
  have hr : Selector.realizes t A B 41 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 767) (rev := false) (d := 41) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 234 59 109 3 104 = [235, 270] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row31186 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 767 → positive (val t A B rest) [387, 398] := by
  intro hv
  have hr : Selector.realizes t A B 41 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 767) (rev := false) (d := 41) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 234 59 109 10 100 = [387, 398] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row31204 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 767 → positive (val t A B rest) [282, 283, 284] := by
  intro hv
  have hr : Selector.realizes t A B 41 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 767) (rev := false) (d := 41) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 234 59 109 10 37 = [282, 283, 284] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row31208 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 767 → positive (val t A B rest) [356, 357, 358] := by
  intro hv
  have hr : Selector.realizes t A B 41 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 767) (rev := false) (d := 41) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 234 59 109 18 41 = [356, 357, 358] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row31209 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 768 → positive (val t A B rest) [122, 123, 124] := by
  intro hv
  have hr : Selector.realizes t B A 41 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 768) (rev := true) (d := 41) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 109 18 41 = [122, 123, 124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row31210 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 767 → positive (val t A B rest) [319, 357, 367] := by
  intro hv
  have hr : Selector.realizes t A B 41 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 767) (rev := false) (d := 41) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 234 59 109 41 68 = [319, 357, 367] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row31211 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 768 → positive (val t A B rest) [85, 123, 133] := by
  intro hv
  have hr : Selector.realizes t B A 41 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 768) (rev := true) (d := 41) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 0 59 109 41 68 = [85, 123, 133] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row31226 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 767 → positive (val t A B rest) [302, 303, 304, 305] := by
  intro hv
  have hr : Selector.realizes t A B 41 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 767) (rev := false) (d := 41) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 234 59 109 2 37 = [302, 303, 304, 305] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row31394 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 769 → positive (val t A B rest) [235] := by
  intro hv
  have hr : Selector.realizes t A B 41 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 769) (rev := false) (d := 41) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 234 47 121 7 104 = [235] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row31396 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 769 → positive (val t A B rest) [239] := by
  intro hv
  have hr : Selector.realizes t A B 41 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 769) (rev := false) (d := 41) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 234 47 121 7 112 = [239] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row31397 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 770 → positive (val t A B rest) [5] := by
  intro hv
  have hr : Selector.realizes t B A 41 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 770) (rev := true) (d := 41) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 121 7 112 = [5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row31400 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 769 → positive (val t A B rest) [249] := by
  intro hv
  have hr : Selector.realizes t A B 41 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 769) (rev := false) (d := 41) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 234 47 121 11 112 = [249] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row31402 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 769 → positive (val t A B rest) [275] := by
  intro hv
  have hr : Selector.realizes t A B 41 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 769) (rev := false) (d := 41) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 234 47 121 3 112 = [275] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row31417 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 770 → positive (val t A B rest) [11, 19] := by
  intro hv
  have hr : Selector.realizes t B A 41 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 770) (rev := true) (d := 41) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 121 11 96 = [11, 19] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row31424 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 769 → positive (val t A B rest) [333, 344] := by
  intro hv
  have hr : Selector.realizes t A B 41 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 769) (rev := false) (d := 41) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 234 47 121 6 104 = [333, 344] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row31426 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 769 → positive (val t A B rest) [323, 349] := by
  intro hv
  have hr : Selector.realizes t A B 41 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 769) (rev := false) (d := 41) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 234 47 121 6 112 = [323, 349] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row31428 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 769 → positive (val t A B rest) [323, 376] := by
  intro hv
  have hr : Selector.realizes t A B 41 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 769) (rev := false) (d := 41) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 234 47 121 9 112 = [323, 376] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row31430 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 769 → positive (val t A B rest) [286, 403] := by
  intro hv
  have hr : Selector.realizes t A B 41 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 769) (rev := false) (d := 41) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 234 47 121 10 112 = [286, 403] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row31446 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 769 → positive (val t A B rest) [319, 320, 321] := by
  intro hv
  have hr : Selector.realizes t A B 41 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 769) (rev := false) (d := 41) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 234 47 121 6 41 = [319, 320, 321] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row31447 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 770 → positive (val t A B rest) [85, 86, 87] := by
  intro hv
  have hr : Selector.realizes t B A 41 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 770) (rev := true) (d := 41) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 121 6 41 = [85, 86, 87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row31452 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 769 → positive (val t A B rest) [320, 356, 368] := by
  intro hv
  have hr : Selector.realizes t A B 41 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 769) (rev := false) (d := 41) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 234 47 121 41 80 = [320, 356, 368] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row31453 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 770 → positive (val t A B rest) [86, 122, 134] := by
  intro hv
  have hr : Selector.realizes t B A 41 6 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 770) (rev := true) (d := 41) (i := 6) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 121 41 80 = [86, 122, 134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row31630 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 771 → positive (val t A B rest) [245] := by
  intro hv
  have hr : Selector.realizes t A B 41 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 771) (rev := false) (d := 41) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 234 43 125 11 100 = [245] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row31631 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 772 → positive (val t A B rest) [11] := by
  intro hv
  have hr : Selector.realizes t B A 41 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 772) (rev := true) (d := 41) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 43 125 11 100 = [11] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row31632 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 771 → positive (val t A B rest) [249] := by
  intro hv
  have hr : Selector.realizes t A B 41 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 771) (rev := false) (d := 41) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 234 43 125 11 112 = [249] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row31647 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 772 → positive (val t A B rest) [5, 41] := by
  intro hv
  have hr : Selector.realizes t B A 41 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 772) (rev := true) (d := 41) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 43 125 3 112 = [5, 41] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row31650 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 771 → positive (val t A B rest) [323, 376] := by
  intro hv
  have hr : Selector.realizes t A B 41 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 771) (rev := false) (d := 41) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 234 43 125 9 112 = [323, 376] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row31652 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 771 → positive (val t A B rest) [387, 398] := by
  intro hv
  have hr : Selector.realizes t A B 41 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 771) (rev := false) (d := 41) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 234 43 125 10 100 = [387, 398] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row31654 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 771 → positive (val t A B rest) [286, 403] := by
  intro hv
  have hr : Selector.realizes t A B 41 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 771) (rev := false) (d := 41) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 234 43 125 10 112 = [286, 403] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row31660 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 771 → positive (val t A B rest) [235, 259, 270] := by
  intro hv
  have hr : Selector.realizes t A B 41 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 771) (rev := false) (d := 41) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 234 43 125 3 104 = [235, 259, 270] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row31666 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 771 → positive (val t A B rest) [319, 357, 367] := by
  intro hv
  have hr : Selector.realizes t A B 41 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 771) (rev := false) (d := 41) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 234 43 125 41 68 = [319, 357, 367] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row31667 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 772 → positive (val t A B rest) [85, 123, 133] := by
  intro hv
  have hr : Selector.realizes t B A 41 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 772) (rev := true) (d := 41) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 43 125 41 68 = [85, 123, 133] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row31668 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 771 → positive (val t A B rest) [320, 356, 368] := by
  intro hv
  have hr : Selector.realizes t A B 41 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 771) (rev := false) (d := 41) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 234 43 125 41 80 = [320, 356, 368] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row31669 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 772 → positive (val t A B rest) [86, 122, 134] := by
  intro hv
  have hr : Selector.realizes t B A 41 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 772) (rev := true) (d := 41) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 43 125 41 80 = [86, 122, 134] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row31676 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 771 → positive (val t A B rest) [321, 358, 366, 369] := by
  intro hv
  have hr : Selector.realizes t A B 41 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 771) (rev := false) (d := 41) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 234 43 125 41 64 = [321, 358, 366, 369] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row31677 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 772 → positive (val t A B rest) [87, 124, 132, 135] := by
  intro hv
  have hr : Selector.realizes t B A 41 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 772) (rev := true) (d := 41) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 0 43 125 41 64 = [87, 124, 132, 135] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row31820 (agree : Realizes G t 35616) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [757, 759, 761, 763, 765, 767, 769, 771] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 41, ∀ j ∉ Joint.decode 41, Census.bit 35616 i j = true →
      (82 : Nat).testBit i.val ≠ (82 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 41) :=
    ⟨by decide,fun i => (82 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 41).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 41 →
      (univ \ Joint.decode 41).min' (by decide) ∈ J →
      ∃ i ∈ ([86, 82, 70, 66, 22, 18, 6, 2] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 757) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 757) (rev := false) (d := 41) (i := 86) (by decide) rfl).mpr
      (show Selector.realizes t A B 41 86 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 759) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 759) (rev := false) (d := 41) (i := 82) (by decide) rfl).mpr
      (show Selector.realizes t A B 41 82 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 761) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 761) (rev := false) (d := 41) (i := 70) (by decide) rfl).mpr
      (show Selector.realizes t A B 41 70 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 763) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 763) (rev := false) (d := 41) (i := 66) (by decide) rfl).mpr
      (show Selector.realizes t A B 41 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 765) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 765) (rev := false) (d := 41) (i := 22) (by decide) rfl).mpr
      (show Selector.realizes t A B 41 22 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 767) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 767) (rev := false) (d := 41) (i := 18) (by decide) rfl).mpr
      (show Selector.realizes t A B 41 18 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 769) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 769) (rev := false) (d := 41) (i := 6) (by decide) rfl).mpr
      (show Selector.realizes t A B 41 6 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 771) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 771) (rev := false) (d := 41) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t A B 41 2 from ⟨z,hi⟩)

theorem row31821 (agree : Realizes G t 35616) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [758, 760, 762, 764, 766, 768, 770, 772] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 41, ∀ j ∉ Joint.decode 41, Census.bit 35616 i j = true →
      (82 : Nat).testBit i.val ≠ (82 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 41) :=
    ⟨by decide,fun i => (82 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 41).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 41 →
      (univ \ Joint.decode 41).min' (by decide) ∈ J →
      ∃ i ∈ ([86, 82, 70, 66, 22, 18, 6, 2] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 758) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 758) (rev := true) (d := 41) (i := 86) (by decide) rfl).mpr
      (show Selector.realizes t B A 41 86 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 760) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 760) (rev := true) (d := 41) (i := 82) (by decide) rfl).mpr
      (show Selector.realizes t B A 41 82 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 762) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 762) (rev := true) (d := 41) (i := 70) (by decide) rfl).mpr
      (show Selector.realizes t B A 41 70 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 764) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 764) (rev := true) (d := 41) (i := 66) (by decide) rfl).mpr
      (show Selector.realizes t B A 41 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 766) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 766) (rev := true) (d := 41) (i := 22) (by decide) rfl).mpr
      (show Selector.realizes t B A 41 22 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 768) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 768) (rev := true) (d := 41) (i := 18) (by decide) rfl).mpr
      (show Selector.realizes t B A 41 18 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 770) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 770) (rev := true) (d := 41) (i := 6) (by decide) rfl).mpr
      (show Selector.realizes t B A 41 6 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 772) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 772) (rev := true) (d := 41) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t B A 41 2 from ⟨z,hi⟩)

theorem row31830 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 773 → positive (val t A B rest) [235, 333, 344] := by
  intro hv
  have hr : Selector.realizes t A B 38 89 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 773) (rev := false) (d := 38) (i := 89) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 38 104 6 = [235, 333, 344] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row31832 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 773 → positive (val t A B rest) [239, 323, 349] := by
  intro hv
  have hr : Selector.realizes t A B 38 89 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 773) (rev := false) (d := 38) (i := 89) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 38 112 6 = [239, 323, 349] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row31960 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 775 → positive (val t A B rest) [235, 236, 237] := by
  intro hv
  have hr : Selector.realizes t A B 38 81 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 775) (rev := false) (d := 38) (i := 81) (by decide) rfl).mp hv
  have h : rowsFast raw 234 119 46 7 40 = [235, 236, 237] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row32166 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 777 → positive (val t A B rest) [238, 239, 240] := by
  intro hv
  have hr : Selector.realizes t A B 38 73 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 777) (rev := false) (d := 38) (i := 73) (by decide) rfl).mp hv
  have h : rowsFast raw 234 111 54 7 48 = [238, 239, 240] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row32372 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 779 → positive (val t A B rest) [235, 236, 237] := by
  intro hv
  have hr : Selector.realizes t A B 38 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 779) (rev := false) (d := 38) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 234 103 62 7 40 = [235, 236, 237] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row32374 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 779 → positive (val t A B rest) [238, 239, 240] := by
  intro hv
  have hr : Selector.realizes t A B 38 65 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 779) (rev := false) (d := 38) (i := 65) (by decide) rfl).mp hv
  have h : rowsFast raw 234 103 62 7 48 = [238, 239, 240] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row32572 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 781 → positive (val t A B rest) [245] := by
  intro hv
  have hr : Selector.realizes t A B 38 25 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 781) (rev := false) (d := 38) (i := 25) (by decide) rfl).mp hv
  have h : rowsFast raw 234 63 102 11 100 = [245] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row32774 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 783 → positive (val t A B rest) [235] := by
  intro hv
  have hr : Selector.realizes t A B 38 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 783) (rev := false) (d := 38) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 234 55 110 7 104 = [235] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row32794 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 783 → positive (val t A B rest) [236, 237] := by
  intro hv
  have hr : Selector.realizes t A B 38 17 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 783) (rev := false) (d := 38) (i := 17) (by decide) rfl).mp hv
  have h : rowsFast raw 234 55 110 7 40 = [236, 237] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row33032 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 785 → positive (val t A B rest) [239] := by
  intro hv
  have hr : Selector.realizes t A B 38 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 785) (rev := false) (d := 38) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 234 47 118 7 112 = [239] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row33034 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 785 → positive (val t A B rest) [245] := by
  intro hv
  have hr : Selector.realizes t A B 38 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 785) (rev := false) (d := 38) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 234 47 118 11 100 = [245] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row33052 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 785 → positive (val t A B rest) [238, 240] := by
  intro hv
  have hr : Selector.realizes t A B 38 9 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 785) (rev := false) (d := 38) (i := 9) (by decide) rfl).mp hv
  have h : rowsFast raw 234 47 118 7 48 = [238, 240] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row33292 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 787 → positive (val t A B rest) [239] := by
  intro hv
  have hr : Selector.realizes t A B 38 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 787) (rev := false) (d := 38) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 234 39 126 7 112 = [239] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row33302 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 787 → positive (val t A B rest) [236, 237] := by
  intro hv
  have hr : Selector.realizes t A B 38 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 787) (rev := false) (d := 38) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 234 39 126 7 40 = [236, 237] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row33304 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 787 → positive (val t A B rest) [238, 240] := by
  intro hv
  have hr : Selector.realizes t A B 38 1 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 787) (rev := false) (d := 38) (i := 1) (by decide) rfl).mp hv
  have h : rowsFast raw 234 39 126 7 48 = [238, 240] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row33492 (agree : Realizes G t 35616) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [773, 775, 777, 779, 781, 783, 785, 787] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 38, ∀ j ∉ Joint.decode 38, Census.bit 35616 i j = true →
      (80 : Nat).testBit i.val ≠ (80 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 38) :=
    ⟨by decide,fun i => (80 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 38).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 38 →
      (univ \ Joint.decode 38).min' (by decide) ∈ J →
      ∃ i ∈ ([89, 81, 73, 65, 25, 17, 9, 1] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 773) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 773) (rev := false) (d := 38) (i := 89) (by decide) rfl).mpr
      (show Selector.realizes t A B 38 89 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 775) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 775) (rev := false) (d := 38) (i := 81) (by decide) rfl).mpr
      (show Selector.realizes t A B 38 81 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 777) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 777) (rev := false) (d := 38) (i := 73) (by decide) rfl).mpr
      (show Selector.realizes t A B 38 73 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 779) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 779) (rev := false) (d := 38) (i := 65) (by decide) rfl).mpr
      (show Selector.realizes t A B 38 65 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 781) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 781) (rev := false) (d := 38) (i := 25) (by decide) rfl).mpr
      (show Selector.realizes t A B 38 25 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 783) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 783) (rev := false) (d := 38) (i := 17) (by decide) rfl).mpr
      (show Selector.realizes t A B 38 17 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 785) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 785) (rev := false) (d := 38) (i := 9) (by decide) rfl).mpr
      (show Selector.realizes t A B 38 9 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 787) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 787) (rev := false) (d := 38) (i := 1) (by decide) rfl).mpr
      (show Selector.realizes t A B 38 1 from ⟨z,hi⟩)

theorem row33494 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 789 → positive (val t A B rest) [282] := by
  intro hv
  have hr : Selector.realizes t A B 37 90 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 789) (rev := false) (d := 37) (i := 90) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 37 74 37 = [282] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row33496 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 789 → positive (val t A B rest) [292] := by
  intro hv
  have hr : Selector.realizes t A B 37 90 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 789) (rev := false) (d := 37) (i := 90) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 37 82 37 = [292] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row33498 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 789 → positive (val t A B rest) [302] := by
  intro hv
  have hr : Selector.realizes t A B 37 90 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 789) (rev := false) (d := 37) (i := 90) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 37 66 37 = [302] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row33510 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 789 → positive (val t A B rest) [283, 304] := by
  intro hv
  have hr : Selector.realizes t A B 37 90 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 789) (rev := false) (d := 37) (i := 90) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 37 80 37 = [283, 304] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row33528 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 789 → positive (val t A B rest) [235, 296, 307] := by
  intro hv
  have hr : Selector.realizes t A B 37 90 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 789) (rev := false) (d := 37) (i := 90) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 37 104 5 = [235, 296, 307] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row33530 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 789 → positive (val t A B rest) [239, 286, 312] := by
  intro hv
  have hr : Selector.realizes t A B 37 90 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 789) (rev := false) (d := 37) (i := 90) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 37 112 5 = [239, 286, 312] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row33534 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 789 → positive (val t A B rest) [319, 329, 339] := by
  intro hv
  have hr : Selector.realizes t A B 37 90 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 789) (rev := false) (d := 37) (i := 90) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 37 70 33 = [319, 329, 339] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row33650 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 791 → positive (val t A B rest) [292] := by
  intro hv
  have hr : Selector.realizes t A B 37 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 791) (rev := false) (d := 37) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 234 119 45 82 37 = [292] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row33652 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 791 → positive (val t A B rest) [319] := by
  intro hv
  have hr : Selector.realizes t A B 37 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 791) (rev := false) (d := 37) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 234 119 45 70 41 = [319] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row33664 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 791 → positive (val t A B rest) [282, 302] := by
  intro hv
  have hr : Selector.realizes t A B 37 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 791) (rev := false) (d := 37) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 234 119 45 66 37 = [282, 302] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row33688 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 791 → positive (val t A B rest) [235, 236, 237] := by
  intro hv
  have hr : Selector.realizes t A B 37 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 791) (rev := false) (d := 37) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 234 119 45 7 40 = [235, 236, 237] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row33702 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 791 → positive (val t A B rest) [249, 323, 376] := by
  intro hv
  have hr : Selector.realizes t A B 37 82 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 791) (rev := false) (d := 37) (i := 82) (by decide) rfl).mp hv
  have h : rowsFast raw 234 119 45 112 9 = [249, 323, 376] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row33868 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 793 → positive (val t A B rest) [282] := by
  intro hv
  have hr : Selector.realizes t A B 37 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 793) (rev := false) (d := 37) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 234 111 53 74 37 = [282] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row33870 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 793 → positive (val t A B rest) [329] := by
  intro hv
  have hr : Selector.realizes t A B 37 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 793) (rev := false) (d := 37) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 234 111 53 70 49 = [329] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row33871 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 794 → positive (val t A B rest) [95] := by
  intro hv
  have hr : Selector.realizes t B A 37 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 794) (rev := true) (d := 37) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 53 70 49 = [95] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row33890 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 793 → positive (val t A B rest) [319, 339] := by
  intro hv
  have hr : Selector.realizes t A B 37 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 793) (rev := false) (d := 37) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 234 111 53 70 33 = [319, 339] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row33891 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 794 → positive (val t A B rest) [85, 105] := by
  intro hv
  have hr : Selector.realizes t B A 37 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 794) (rev := true) (d := 37) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 53 70 33 = [85, 105] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row33906 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 793 → positive (val t A B rest) [238, 239, 240] := by
  intro hv
  have hr : Selector.realizes t A B 37 74 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 793) (rev := false) (d := 37) (i := 74) (by decide) rfl).mp hv
  have h : rowsFast raw 234 111 53 7 48 = [238, 239, 240] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row34086 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 795 → positive (val t A B rest) [319] := by
  intro hv
  have hr : Selector.realizes t A B 37 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 795) (rev := false) (d := 37) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 234 103 61 70 41 = [319] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row34088 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 795 → positive (val t A B rest) [329] := by
  intro hv
  have hr : Selector.realizes t A B 37 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 795) (rev := false) (d := 37) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 234 103 61 70 49 = [329] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row34112 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 795 → positive (val t A B rest) [235, 236, 237] := by
  intro hv
  have hr : Selector.realizes t A B 37 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 795) (rev := false) (d := 37) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 234 103 61 7 40 = [235, 236, 237] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row34114 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 795 → positive (val t A B rest) [238, 239, 240] := by
  intro hv
  have hr : Selector.realizes t A B 37 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 795) (rev := false) (d := 37) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 234 103 61 7 48 = [238, 239, 240] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row34116 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 795 → positive (val t A B rest) [282, 292, 302] := by
  intro hv
  have hr : Selector.realizes t A B 37 66 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 795) (rev := false) (d := 37) (i := 66) (by decide) rfl).mp hv
  have h : rowsFast raw 234 103 61 66 37 = [282, 292, 302] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row34278 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 797 → positive (val t A B rest) [245] := by
  intro hv
  have hr : Selector.realizes t A B 37 26 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 797) (rev := false) (d := 37) (i := 26) (by decide) rfl).mp hv
  have h : rowsFast raw 234 63 101 11 100 = [245] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row34280 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 797 → positive (val t A B rest) [255] := by
  intro hv
  have hr : Selector.realizes t A B 37 26 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 797) (rev := false) (d := 37) (i := 26) (by decide) rfl).mp hv
  have h : rowsFast raw 234 63 101 19 100 = [255] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row34282 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 797 → positive (val t A B rest) [265] := by
  intro hv
  have hr : Selector.realizes t A B 37 26 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 797) (rev := false) (d := 37) (i := 26) (by decide) rfl).mp hv
  have h : rowsFast raw 234 63 101 3 100 = [265] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row34298 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 797 → positive (val t A B rest) [387, 398] := by
  intro hv
  have hr : Selector.realizes t A B 37 26 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 797) (rev := false) (d := 37) (i := 26) (by decide) rfl).mp hv
  have h : rowsFast raw 234 63 101 10 100 = [387, 398] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row34304 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 797 → positive (val t A B rest) [235, 239, 243] := by
  intro hv
  have hr : Selector.realizes t A B 37 26 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 797) (rev := false) (d := 37) (i := 26) (by decide) rfl).mp hv
  have h : rowsFast raw 234 63 101 7 96 = [235, 239, 243] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row34312 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 797 → positive (val t A B rest) [282, 283, 284] := by
  intro hv
  have hr : Selector.realizes t A B 37 26 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 797) (rev := false) (d := 37) (i := 26) (by decide) rfl).mp hv
  have h : rowsFast raw 234 63 101 10 37 = [282, 283, 284] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row34314 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 797 → positive (val t A B rest) [292, 293, 294] := by
  intro hv
  have hr : Selector.realizes t A B 37 26 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 797) (rev := false) (d := 37) (i := 26) (by decide) rfl).mp hv
  have h : rowsFast raw 234 63 101 18 37 = [292, 293, 294] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row34324 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 797 → positive (val t A B rest) [302, 303, 304, 305] := by
  intro hv
  have hr : Selector.realizes t A B 37 26 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 797) (rev := false) (d := 37) (i := 26) (by decide) rfl).mp hv
  have h : rowsFast raw 234 63 101 2 37 = [302, 303, 304, 305] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row34468 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 799 → positive (val t A B rest) [235] := by
  intro hv
  have hr : Selector.realizes t A B 37 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 799) (rev := false) (d := 37) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 234 55 109 7 104 = [235] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row34470 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 799 → positive (val t A B rest) [255] := by
  intro hv
  have hr : Selector.realizes t A B 37 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 799) (rev := false) (d := 37) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 234 55 109 19 100 = [255] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row34472 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 799 → positive (val t A B rest) [259] := by
  intro hv
  have hr : Selector.realizes t A B 37 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 799) (rev := false) (d := 37) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 234 55 109 19 104 = [259] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row34476 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 799 → positive (val t A B rest) [270] := by
  intro hv
  have hr : Selector.realizes t A B 37 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 799) (rev := false) (d := 37) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 234 55 109 3 104 = [270] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row34478 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 799 → positive (val t A B rest) [236, 237] := by
  intro hv
  have hr : Selector.realizes t A B 37 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 799) (rev := false) (d := 37) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 234 55 109 7 40 = [236, 237] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row34494 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 799 → positive (val t A B rest) [296, 307] := by
  intro hv
  have hr : Selector.realizes t A B 37 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 799) (rev := false) (d := 37) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 234 55 109 5 104 = [296, 307] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row34496 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 799 → positive (val t A B rest) [333, 344] := by
  intro hv
  have hr : Selector.realizes t A B 37 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 799) (rev := false) (d := 37) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 234 55 109 6 104 = [333, 344] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row34500 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 799 → positive (val t A B rest) [333, 420] := by
  intro hv
  have hr : Selector.realizes t A B 37 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 799) (rev := false) (d := 37) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 234 55 109 17 104 = [333, 420] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row34504 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 799 → positive (val t A B rest) [296, 437] := by
  intro hv
  have hr : Selector.realizes t A B 37 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 799) (rev := false) (d := 37) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 234 55 109 18 104 = [296, 437] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row34514 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 799 → positive (val t A B rest) [292, 293, 294] := by
  intro hv
  have hr : Selector.realizes t A B 37 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 799) (rev := false) (d := 37) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 234 55 109 18 37 = [292, 293, 294] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row34516 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 799 → positive (val t A B rest) [282, 293, 303] := by
  intro hv
  have hr : Selector.realizes t A B 37 18 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 799) (rev := false) (d := 37) (i := 18) (by decide) rfl).mp hv
  have h : rowsFast raw 234 55 109 37 72 = [282, 293, 303] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row34704 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 801 → positive (val t A B rest) [239] := by
  intro hv
  have hr : Selector.realizes t A B 37 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 801) (rev := false) (d := 37) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 234 47 117 7 112 = [239] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row34706 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 801 → positive (val t A B rest) [245] := by
  intro hv
  have hr : Selector.realizes t A B 37 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 801) (rev := false) (d := 37) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 234 47 117 11 100 = [245] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row34708 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 801 → positive (val t A B rest) [249] := by
  intro hv
  have hr : Selector.realizes t A B 37 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 801) (rev := false) (d := 37) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 234 47 117 11 112 = [249] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row34710 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 801 → positive (val t A B rest) [253] := by
  intro hv
  have hr : Selector.realizes t A B 37 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 801) (rev := false) (d := 37) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 234 47 117 11 96 = [253] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row34712 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 801 → positive (val t A B rest) [275] := by
  intro hv
  have hr : Selector.realizes t A B 37 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 801) (rev := false) (d := 37) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 234 47 117 3 112 = [275] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row34714 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 801 → positive (val t A B rest) [238, 240] := by
  intro hv
  have hr : Selector.realizes t A B 37 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 801) (rev := false) (d := 37) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 234 47 117 7 48 = [238, 240] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row34718 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 801 → positive (val t A B rest) [235, 243] := by
  intro hv
  have hr : Selector.realizes t A B 37 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 801) (rev := false) (d := 37) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 234 47 117 7 96 = [235, 243] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row34732 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 801 → positive (val t A B rest) [323, 349] := by
  intro hv
  have hr : Selector.realizes t A B 37 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 801) (rev := false) (d := 37) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 234 47 117 6 112 = [323, 349] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row34736 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 801 → positive (val t A B rest) [323, 376] := by
  intro hv
  have hr : Selector.realizes t A B 37 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 801) (rev := false) (d := 37) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 234 47 117 9 112 = [323, 376] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row34750 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 801 → positive (val t A B rest) [282, 283, 284] := by
  intro hv
  have hr : Selector.realizes t A B 37 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 801) (rev := false) (d := 37) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 234 47 117 10 37 = [282, 283, 284] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row34752 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 801 → positive (val t A B rest) [283, 292, 304] := by
  intro hv
  have hr : Selector.realizes t A B 37 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 801) (rev := false) (d := 37) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 234 47 117 37 80 = [283, 292, 304] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row34756 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 801 → positive (val t A B rest) [319, 357, 367] := by
  intro hv
  have hr : Selector.realizes t A B 37 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 801) (rev := false) (d := 37) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 234 47 117 41 68 = [319, 357, 367] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row34758 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 801 → positive (val t A B rest) [320, 356, 368] := by
  intro hv
  have hr : Selector.realizes t A B 37 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 801) (rev := false) (d := 37) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 234 47 117 41 80 = [320, 356, 368] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row34772 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 801 → positive (val t A B rest) [321, 358, 366, 369] := by
  intro hv
  have hr : Selector.realizes t A B 37 10 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 801) (rev := false) (d := 37) (i := 10) (by decide) rfl).mp hv
  have h : rowsFast raw 234 47 117 41 64 = [321, 358, 366, 369] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row34940 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 803 → positive (val t A B rest) [235] := by
  intro hv
  have hr : Selector.realizes t A B 37 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 803) (rev := false) (d := 37) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 234 39 125 7 104 = [235] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row34942 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 803 → positive (val t A B rest) [239] := by
  intro hv
  have hr : Selector.realizes t A B 37 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 803) (rev := false) (d := 37) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 234 39 125 7 112 = [239] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row34944 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 803 → positive (val t A B rest) [243] := by
  intro hv
  have hr : Selector.realizes t A B 37 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 803) (rev := false) (d := 37) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 234 39 125 7 96 = [243] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row34946 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 803 → positive (val t A B rest) [236, 237] := by
  intro hv
  have hr : Selector.realizes t A B 37 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 803) (rev := false) (d := 37) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 234 39 125 7 40 = [236, 237] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row34948 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 803 → positive (val t A B rest) [238, 240] := by
  intro hv
  have hr : Selector.realizes t A B 37 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 803) (rev := false) (d := 37) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 234 39 125 7 48 = [238, 240] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row34950 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 803 → positive (val t A B rest) [238, 241] := by
  intro hv
  have hr : Selector.realizes t A B 37 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 803) (rev := false) (d := 37) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 234 39 125 7 72 = [238, 241] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row34952 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 803 → positive (val t A B rest) [236, 242] := by
  intro hv
  have hr : Selector.realizes t A B 37 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 803) (rev := false) (d := 37) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 234 39 125 7 80 = [236, 242] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row34956 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 803 → positive (val t A B rest) [249, 275] := by
  intro hv
  have hr : Selector.realizes t A B 37 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 803) (rev := false) (d := 37) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 234 39 125 3 112 = [249, 275] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row34964 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 803 → positive (val t A B rest) [323, 349] := by
  intro hv
  have hr : Selector.realizes t A B 37 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 803) (rev := false) (d := 37) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 234 39 125 6 112 = [323, 349] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row34966 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 803 → positive (val t A B rest) [237, 240, 244] := by
  intro hv
  have hr : Selector.realizes t A B 37 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 803) (rev := false) (d := 37) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 234 39 125 7 64 = [237, 240, 244] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row34968 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 803 → positive (val t A B rest) [241, 242, 244] := by
  intro hv
  have hr : Selector.realizes t A B 37 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 803) (rev := false) (d := 37) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 234 39 125 7 32 = [241, 242, 244] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row34974 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 803 → positive (val t A B rest) [282, 293, 303] := by
  intro hv
  have hr : Selector.realizes t A B 37 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 803) (rev := false) (d := 37) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 234 39 125 37 72 = [282, 293, 303] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row34976 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 803 → positive (val t A B rest) [283, 292, 304] := by
  intro hv
  have hr : Selector.realizes t A B 37 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 803) (rev := false) (d := 37) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 234 39 125 37 80 = [283, 292, 304] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row34986 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 803 → positive (val t A B rest) [284, 294, 302, 305] := by
  intro hv
  have hr : Selector.realizes t A B 37 2 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 803) (rev := false) (d := 37) (i := 2) (by decide) rfl).mp hv
  have h : rowsFast raw 234 39 125 37 64 = [284, 294, 302, 305] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row35130 (agree : Realizes G t 35616) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [789, 791, 793, 795, 797, 799, 801, 803] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 37, ∀ j ∉ Joint.decode 37, Census.bit 35616 i j = true →
      (82 : Nat).testBit i.val ≠ (82 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 37) :=
    ⟨by decide,fun i => (82 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 37).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 37 →
      (univ \ Joint.decode 37).min' (by decide) ∈ J →
      ∃ i ∈ ([90, 82, 74, 66, 26, 18, 10, 2] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 789) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 789) (rev := false) (d := 37) (i := 90) (by decide) rfl).mpr
      (show Selector.realizes t A B 37 90 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 791) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 791) (rev := false) (d := 37) (i := 82) (by decide) rfl).mpr
      (show Selector.realizes t A B 37 82 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 793) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 793) (rev := false) (d := 37) (i := 74) (by decide) rfl).mpr
      (show Selector.realizes t A B 37 74 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 795) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 795) (rev := false) (d := 37) (i := 66) (by decide) rfl).mpr
      (show Selector.realizes t A B 37 66 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 797) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 797) (rev := false) (d := 37) (i := 26) (by decide) rfl).mpr
      (show Selector.realizes t A B 37 26 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 799) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 799) (rev := false) (d := 37) (i := 18) (by decide) rfl).mpr
      (show Selector.realizes t A B 37 18 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 801) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 801) (rev := false) (d := 37) (i := 10) (by decide) rfl).mpr
      (show Selector.realizes t A B 37 10 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 803) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 803) (rev := false) (d := 37) (i := 2) (by decide) rfl).mpr
      (show Selector.realizes t A B 37 2 from ⟨z,hi⟩)

theorem row42652 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 885 → positive (val t A B rest) [255] := by
  intro hv
  have hr : Selector.realizes t A B 19 108 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 885) (rev := false) (d := 19) (i := 108) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 19 100 19 = [255] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42653 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 886 → positive (val t A B rest) [21] := by
  intro hv
  have hr : Selector.realizes t B A 19 108 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 886) (rev := true) (d := 19) (i := 108) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 19 100 19 = [21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42666 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 885 → positive (val t A B rest) [245, 265] := by
  intro hv
  have hr : Selector.realizes t A B 19 108 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 885) (rev := false) (d := 19) (i := 108) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 19 100 3 = [245, 265] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42668 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 885 → positive (val t A B rest) [235, 270] := by
  intro hv
  have hr : Selector.realizes t A B 19 108 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 885) (rev := false) (d := 19) (i := 108) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 19 104 3 = [235, 270] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42670 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 885 → positive (val t A B rest) [387, 415] := by
  intro hv
  have hr : Selector.realizes t A B 19 108 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 885) (rev := false) (d := 19) (i := 108) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 19 100 17 = [387, 415] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42688 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 885 → positive (val t A B rest) [329, 332, 335] := by
  intro hv
  have hr : Selector.realizes t A B 19 108 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 885) (rev := false) (d := 19) (i := 108) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 19 70 17 = [329, 332, 335] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42690 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 885 → positive (val t A B rest) [356, 357, 358] := by
  intro hv
  have hr : Selector.realizes t A B 19 108 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 885) (rev := false) (d := 19) (i := 108) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 19 41 18 = [356, 357, 358] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42808 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 887 → positive (val t A B rest) [245] := by
  intro hv
  have hr : Selector.realizes t A B 19 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 887) (rev := false) (d := 19) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 234 119 27 100 11 = [245] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42810 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 887 → positive (val t A B rest) [249] := by
  intro hv
  have hr : Selector.realizes t A B 19 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 887) (rev := false) (d := 19) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 234 119 27 112 11 = [249] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42815 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 888 → positive (val t A B rest) [21] := by
  intro hv
  have hr : Selector.realizes t B A 19 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 888) (rev := true) (d := 19) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 0 119 27 100 19 = [21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row42836 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 887 → positive (val t A B rest) [323, 376] := by
  intro hv
  have hr : Selector.realizes t A B 19 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 887) (rev := false) (d := 19) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 234 119 27 112 9 = [323, 376] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42838 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 887 → positive (val t A B rest) [387, 398] := by
  intro hv
  have hr : Selector.realizes t A B 19 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 887) (rev := false) (d := 19) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 234 119 27 100 10 = [387, 398] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42840 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 887 → positive (val t A B rest) [286, 403] := by
  intro hv
  have hr : Selector.realizes t A B 19 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 887) (rev := false) (d := 19) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 234 119 27 112 10 = [286, 403] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42842 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 887 → positive (val t A B rest) [387, 415] := by
  intro hv
  have hr : Selector.realizes t A B 19 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 887) (rev := false) (d := 19) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 234 119 27 100 17 = [387, 415] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42858 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 887 → positive (val t A B rest) [319, 322, 325] := by
  intro hv
  have hr : Selector.realizes t A B 19 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 887) (rev := false) (d := 19) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 234 119 27 70 9 = [319, 322, 325] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42860 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 887 → positive (val t A B rest) [329, 332, 335] := by
  intro hv
  have hr : Selector.realizes t A B 19 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 887) (rev := false) (d := 19) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 234 119 27 70 17 = [329, 332, 335] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row42878 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 887 → positive (val t A B rest) [339, 343, 347, 351] := by
  intro hv
  have hr : Selector.realizes t A B 19 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 887) (rev := false) (d := 19) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 234 119 27 70 1 = [339, 343, 347, 351] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43026 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 889 → positive (val t A B rest) [329] := by
  intro hv
  have hr : Selector.realizes t A B 19 76 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 889) (rev := false) (d := 19) (i := 76) (by decide) rfl).mp hv
  have h : rowsFast raw 234 95 51 70 49 = [329] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43036 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 889 → positive (val t A B rest) [319, 339] := by
  intro hv
  have hr : Selector.realizes t A B 19 76 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 889) (rev := false) (d := 19) (i := 76) (by decide) rfl).mp hv
  have h : rowsFast raw 234 95 51 70 33 = [319, 339] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43044 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 889 → positive (val t A B rest) [282, 393] := by
  intro hv
  have hr : Selector.realizes t A B 19 76 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 889) (rev := false) (d := 19) (i := 76) (by decide) rfl).mp hv
  have h : rowsFast raw 234 95 51 74 33 = [282, 393] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43053 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 890 → positive (val t A B rest) [4, 5, 6] := by
  intro hv
  have hr : Selector.realizes t B A 19 76 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 890) (rev := true) (d := 19) (i := 76) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 51 7 48 = [4, 5, 6] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row43216 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 891 → positive (val t A B rest) [319] := by
  intro hv
  have hr : Selector.realizes t A B 19 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 891) (rev := false) (d := 19) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 234 87 59 70 41 = [319] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43218 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 891 → positive (val t A B rest) [329] := by
  intro hv
  have hr : Selector.realizes t A B 19 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 891) (rev := false) (d := 19) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 234 87 59 70 49 = [329] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43254 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 891 → positive (val t A B rest) [235, 236, 237] := by
  intro hv
  have hr : Selector.realizes t A B 19 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 891) (rev := false) (d := 19) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 234 87 59 7 40 = [235, 236, 237] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43255 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 892 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 19 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 892) (rev := true) (d := 19) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 0 87 59 7 40 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row43454 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 893 → positive (val t A B rest) [356] := by
  intro hv
  have hr : Selector.realizes t A B 19 44 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 893) (rev := false) (d := 19) (i := 44) (by decide) rfl).mp hv
  have h : rowsFast raw 234 63 83 41 82 = [356] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43470 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 893 → positive (val t A B rest) [319, 366] := by
  intro hv
  have hr : Selector.realizes t A B 19 44 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 893) (rev := false) (d := 19) (i := 44) (by decide) rfl).mp hv
  have h : rowsFast raw 234 63 83 41 66 = [319, 366] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43479 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 894 → positive (val t A B rest) [2, 5, 8] := by
  intro hv
  have hr : Selector.realizes t B A 19 44 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 894) (rev := true) (d := 19) (i := 44) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 83 7 80 = [2, 5, 8] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row43486 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 893 → positive (val t A B rest) [329, 383, 410] := by
  intro hv
  have hr : Selector.realizes t A B 19 44 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 893) (rev := false) (d := 19) (i := 44) (by decide) rfl).mp hv
  have h : rowsFast raw 234 63 83 49 66 = [329, 383, 410] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43642 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 895 → positive (val t A B rest) [282] := by
  intro hv
  have hr : Selector.realizes t A B 19 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 895) (rev := false) (d := 19) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 234 55 91 37 74 = [282] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43644 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 895 → positive (val t A B rest) [292] := by
  intro hv
  have hr : Selector.realizes t A B 19 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 895) (rev := false) (d := 19) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 234 55 91 37 82 = [292] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43646 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 895 → positive (val t A B rest) [302] := by
  intro hv
  have hr : Selector.realizes t A B 19 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 895) (rev := false) (d := 19) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 234 55 91 37 66 = [302] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43683 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 896 → positive (val t A B rest) [2, 5, 8] := by
  intro hv
  have hr : Selector.realizes t B A 19 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 896) (rev := true) (d := 19) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 0 55 91 7 80 = [2, 5, 8] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row43878 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 897 → positive (val t A B rest) [239] := by
  intro hv
  have hr : Selector.realizes t A B 19 12 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 897) (rev := false) (d := 19) (i := 12) (by decide) rfl).mp hv
  have h : rowsFast raw 234 31 115 7 112 = [239] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43879 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 898 → positive (val t A B rest) [5] := by
  intro hv
  have hr : Selector.realizes t B A 19 12 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 898) (rev := true) (d := 19) (i := 12) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 115 7 112 = [5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row43880 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 897 → positive (val t A B rest) [249] := by
  intro hv
  have hr : Selector.realizes t A B 19 12 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 897) (rev := false) (d := 19) (i := 12) (by decide) rfl).mp hv
  have h : rowsFast raw 234 31 115 11 112 = [249] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43882 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 897 → positive (val t A B rest) [275] := by
  intro hv
  have hr : Selector.realizes t A B 19 12 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 897) (rev := false) (d := 19) (i := 12) (by decide) rfl).mp hv
  have h : rowsFast raw 234 31 115 3 112 = [275] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43884 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 897 → positive (val t A B rest) [238, 240] := by
  intro hv
  have hr : Selector.realizes t A B 19 12 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 897) (rev := false) (d := 19) (i := 12) (by decide) rfl).mp hv
  have h : rowsFast raw 234 31 115 7 48 = [238, 240] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43886 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 897 → positive (val t A B rest) [236, 242] := by
  intro hv
  have hr : Selector.realizes t A B 19 12 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 897) (rev := false) (d := 19) (i := 12) (by decide) rfl).mp hv
  have h : rowsFast raw 234 31 115 7 80 = [236, 242] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43888 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 897 → positive (val t A B rest) [235, 243] := by
  intro hv
  have hr : Selector.realizes t A B 19 12 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 897) (rev := false) (d := 19) (i := 12) (by decide) rfl).mp hv
  have h : rowsFast raw 234 31 115 7 96 = [235, 243] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43898 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 897 → positive (val t A B rest) [323, 349] := by
  intro hv
  have hr : Selector.realizes t A B 19 12 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 897) (rev := false) (d := 19) (i := 12) (by decide) rfl).mp hv
  have h : rowsFast raw 234 31 115 6 112 = [323, 349] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43900 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 897 → positive (val t A B rest) [323, 376] := by
  intro hv
  have hr : Selector.realizes t A B 19 12 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 897) (rev := false) (d := 19) (i := 12) (by decide) rfl).mp hv
  have h : rowsFast raw 234 31 115 9 112 = [323, 376] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row43902 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 897 → positive (val t A B rest) [286, 403] := by
  intro hv
  have hr : Selector.realizes t A B 19 12 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 897) (rev := false) (d := 19) (i := 12) (by decide) rfl).mp hv
  have h : rowsFast raw 234 31 115 10 112 = [286, 403] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row44070 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 899 → positive (val t A B rest) [235] := by
  intro hv
  have hr : Selector.realizes t A B 19 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 899) (rev := false) (d := 19) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 234 23 123 7 104 = [235] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row44071 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 900 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 19 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 900) (rev := true) (d := 19) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 0 23 123 7 104 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row44072 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 899 → positive (val t A B rest) [239] := by
  intro hv
  have hr : Selector.realizes t A B 19 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 899) (rev := false) (d := 19) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 234 23 123 7 112 = [239] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row44074 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 899 → positive (val t A B rest) [243] := by
  intro hv
  have hr : Selector.realizes t A B 19 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 899) (rev := false) (d := 19) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 234 23 123 7 96 = [243] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row44078 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 899 → positive (val t A B rest) [270] := by
  intro hv
  have hr : Selector.realizes t A B 19 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 899) (rev := false) (d := 19) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 234 23 123 3 104 = [270] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row44092 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 899 → positive (val t A B rest) [255, 263] := by
  intro hv
  have hr : Selector.realizes t A B 19 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 899) (rev := false) (d := 19) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 234 23 123 19 96 = [255, 263] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row44102 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 899 → positive (val t A B rest) [323, 349] := by
  intro hv
  have hr : Selector.realizes t A B 19 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 899) (rev := false) (d := 19) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 234 23 123 6 112 = [323, 349] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row44110 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 899 → positive (val t A B rest) [241, 242, 244] := by
  intro hv
  have hr : Selector.realizes t A B 19 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 899) (rev := false) (d := 19) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 234 23 123 7 32 = [241, 242, 244] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row44288 (agree : Realizes G t 35616) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [885, 887, 889, 891, 893, 895, 897, 899] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 19, ∀ j ∉ Joint.decode 19, Census.bit 35616 i j = true →
      (104 : Nat).testBit i.val ≠ (104 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 19) :=
    ⟨by decide,fun i => (104 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 19).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 19 →
      (univ \ Joint.decode 19).min' (by decide) ∈ J →
      ∃ i ∈ ([108, 100, 76, 68, 44, 36, 12, 4] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 885) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 885) (rev := false) (d := 19) (i := 108) (by decide) rfl).mpr
      (show Selector.realizes t A B 19 108 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 887) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 887) (rev := false) (d := 19) (i := 100) (by decide) rfl).mpr
      (show Selector.realizes t A B 19 100 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 889) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 889) (rev := false) (d := 19) (i := 76) (by decide) rfl).mpr
      (show Selector.realizes t A B 19 76 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 891) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 891) (rev := false) (d := 19) (i := 68) (by decide) rfl).mpr
      (show Selector.realizes t A B 19 68 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 893) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 893) (rev := false) (d := 19) (i := 44) (by decide) rfl).mpr
      (show Selector.realizes t A B 19 44 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 895) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 895) (rev := false) (d := 19) (i := 36) (by decide) rfl).mpr
      (show Selector.realizes t A B 19 36 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 897) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 897) (rev := false) (d := 19) (i := 12) (by decide) rfl).mpr
      (show Selector.realizes t A B 19 12 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 899) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 899) (rev := false) (d := 19) (i := 4) (by decide) rfl).mpr
      (show Selector.realizes t A B 19 4 from ⟨z,hi⟩)

theorem row44289 (agree : Realizes G t 35616) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [886, 888, 890, 892, 894, 896, 898, 900] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 19, ∀ j ∉ Joint.decode 19, Census.bit 35616 i j = true →
      (104 : Nat).testBit i.val ≠ (104 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 19) :=
    ⟨by decide,fun i => (104 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 19).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 19 →
      (univ \ Joint.decode 19).min' (by decide) ∈ J →
      ∃ i ∈ ([108, 100, 76, 68, 44, 36, 12, 4] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 886) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 886) (rev := true) (d := 19) (i := 108) (by decide) rfl).mpr
      (show Selector.realizes t B A 19 108 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 888) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 888) (rev := true) (d := 19) (i := 100) (by decide) rfl).mpr
      (show Selector.realizes t B A 19 100 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 890) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 890) (rev := true) (d := 19) (i := 76) (by decide) rfl).mpr
      (show Selector.realizes t B A 19 76 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 892) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 892) (rev := true) (d := 19) (i := 68) (by decide) rfl).mpr
      (show Selector.realizes t B A 19 68 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 894) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 894) (rev := true) (d := 19) (i := 44) (by decide) rfl).mpr
      (show Selector.realizes t B A 19 44 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 896) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 896) (rev := true) (d := 19) (i := 36) (by decide) rfl).mpr
      (show Selector.realizes t B A 19 36 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 898) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 898) (rev := true) (d := 19) (i := 12) (by decide) rfl).mpr
      (show Selector.realizes t B A 19 12 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 900) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 900) (rev := true) (d := 19) (i := 4) (by decide) rfl).mpr
      (show Selector.realizes t B A 19 4 from ⟨z,hi⟩)

theorem row47391 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 934 → positive (val t A B rest) [11] := by
  intro hv
  have hr : Selector.realizes t B A 11 116 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 934) (rev := true) (d := 11) (i := 116) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 11 100 11 = [11] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row47393 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 934 → positive (val t A B rest) [15] := by
  intro hv
  have hr : Selector.realizes t B A 11 116 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 934) (rev := true) (d := 11) (i := 116) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 11 112 11 = [15] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row47406 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 933 → positive (val t A B rest) [239, 275] := by
  intro hv
  have hr : Selector.realizes t A B 11 116 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 933) (rev := false) (d := 11) (i := 116) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 11 112 3 = [239, 275] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row47407 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 934 → positive (val t A B rest) [5, 41] := by
  intro hv
  have hr : Selector.realizes t B A 11 116 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 934) (rev := true) (d := 11) (i := 116) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 11 112 3 = [5, 41] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row47420 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 933 → positive (val t A B rest) [235, 259, 270] := by
  intro hv
  have hr : Selector.realizes t A B 11 116 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 933) (rev := false) (d := 11) (i := 116) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 11 104 3 = [235, 259, 270] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row47421 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 934 → positive (val t A B rest) [1, 25, 36] := by
  intro hv
  have hr : Selector.realizes t B A 11 116 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 934) (rev := true) (d := 11) (i := 116) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 11 104 3 = [1, 25, 36] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row47426 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 933 → positive (val t A B rest) [319, 322, 325] := by
  intro hv
  have hr : Selector.realizes t A B 11 116 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 933) (rev := false) (d := 11) (i := 116) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 11 70 9 = [319, 322, 325] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row47547 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 936 → positive (val t A B rest) [11] := by
  intro hv
  have hr : Selector.realizes t B A 11 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 936) (rev := true) (d := 11) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 27 100 11 = [11] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row47549 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 936 → positive (val t A B rest) [21] := by
  intro hv
  have hr : Selector.realizes t B A 11 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 936) (rev := true) (d := 11) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 27 100 19 = [21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row47551 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 936 → positive (val t A B rest) [25] := by
  intro hv
  have hr : Selector.realizes t B A 11 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 936) (rev := true) (d := 11) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 27 104 19 = [25] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row47555 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 936 → positive (val t A B rest) [31] := by
  intro hv
  have hr : Selector.realizes t B A 11 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 936) (rev := true) (d := 11) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 27 100 3 = [31] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row47570 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 935 → positive (val t A B rest) [235, 270] := by
  intro hv
  have hr : Selector.realizes t A B 11 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 935) (rev := false) (d := 11) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 234 111 27 104 3 = [235, 270] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row47578 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 935 → positive (val t A B rest) [333, 420] := by
  intro hv
  have hr : Selector.realizes t A B 11 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 935) (rev := false) (d := 11) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 234 111 27 104 17 = [333, 420] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row47582 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 935 → positive (val t A B rest) [296, 437] := by
  intro hv
  have hr : Selector.realizes t A B 11 100 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 935) (rev := false) (d := 11) (i := 100) (by decide) rfl).mp hv
  have h : rowsFast raw 234 111 27 104 18 = [296, 437] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row47764 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 937 → positive (val t A B rest) [319] := by
  intro hv
  have hr : Selector.realizes t A B 11 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 937) (rev := false) (d := 11) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 234 95 43 70 41 = [319] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row47790 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 937 → positive (val t A B rest) [235, 236, 237] := by
  intro hv
  have hr : Selector.realizes t A B 11 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 937) (rev := false) (d := 11) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 234 95 43 7 40 = [235, 236, 237] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row47791 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 938 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 11 84 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 938) (rev := true) (d := 11) (i := 84) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 43 7 40 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row47954 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 939 → positive (val t A B rest) [319] := by
  intro hv
  have hr : Selector.realizes t A B 11 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 939) (rev := false) (d := 11) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 234 79 59 70 41 = [319] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row47992 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 939 → positive (val t A B rest) [235, 236, 237] := by
  intro hv
  have hr : Selector.realizes t A B 11 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 939) (rev := false) (d := 11) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 234 79 59 7 40 = [235, 236, 237] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row47993 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 940 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 11 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 940) (rev := true) (d := 11) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 59 7 40 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row47994 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 939 → positive (val t A B rest) [238, 239, 240] := by
  intro hv
  have hr : Selector.realizes t A B 11 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 939) (rev := false) (d := 11) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 234 79 59 7 48 = [238, 239, 240] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row47995 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 940 → positive (val t A B rest) [4, 5, 6] := by
  intro hv
  have hr : Selector.realizes t B A 11 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 940) (rev := true) (d := 11) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 59 7 48 = [4, 5, 6] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row48020 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 939 → positive (val t A B rest) [241, 242, 243, 244] := by
  intro hv
  have hr : Selector.realizes t A B 11 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 939) (rev := false) (d := 11) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 234 79 59 7 32 = [241, 242, 243, 244] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row48021 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 940 → positive (val t A B rest) [7, 8, 9, 10] := by
  intro hv
  have hr : Selector.realizes t B A 11 68 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 940) (rev := true) (d := 11) (i := 68) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 59 7 32 = [7, 8, 9, 10] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row48190 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 941 → positive (val t A B rest) [282] := by
  intro hv
  have hr : Selector.realizes t A B 11 52 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 941) (rev := false) (d := 11) (i := 52) (by decide) rfl).mp hv
  have h : rowsFast raw 234 63 75 37 74 = [282] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row48191 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 942 → positive (val t A B rest) [48] := by
  intro hv
  have hr : Selector.realizes t B A 11 52 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 942) (rev := true) (d := 11) (i := 52) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 75 37 74 = [48] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row48212 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 941 → positive (val t A B rest) [329, 410] := by
  intro hv
  have hr : Selector.realizes t A B 11 52 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 941) (rev := false) (d := 11) (i := 52) (by decide) rfl).mp hv
  have h : rowsFast raw 234 63 75 49 66 = [329, 410] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row48216 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 941 → positive (val t A B rest) [235, 238, 241] := by
  intro hv
  have hr : Selector.realizes t A B 11 52 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 941) (rev := false) (d := 11) (i := 52) (by decide) rfl).mp hv
  have h : rowsFast raw 234 63 75 7 72 = [235, 238, 241] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row48217 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 942 → positive (val t A B rest) [1, 4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 11 52 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 942) (rev := true) (d := 11) (i := 52) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 75 7 72 = [1, 4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row48224 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 941 → positive (val t A B rest) [319, 356, 366] := by
  intro hv
  have hr : Selector.realizes t A B 11 52 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 941) (rev := false) (d := 11) (i := 52) (by decide) rfl).mp hv
  have h : rowsFast raw 234 63 75 41 66 = [319, 356, 366] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row48380 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 943 → positive (val t A B rest) [282] := by
  intro hv
  have hr : Selector.realizes t A B 11 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 943) (rev := false) (d := 11) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 234 47 91 37 74 = [282] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row48381 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 944 → positive (val t A B rest) [48] := by
  intro hv
  have hr : Selector.realizes t B A 11 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 944) (rev := true) (d := 11) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 91 37 74 = [48] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row48382 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 943 → positive (val t A B rest) [292] := by
  intro hv
  have hr : Selector.realizes t A B 11 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 943) (rev := false) (d := 11) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 234 47 91 37 82 = [292] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row48384 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 943 → positive (val t A B rest) [302] := by
  intro hv
  have hr : Selector.realizes t A B 11 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 943) (rev := false) (d := 11) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 234 47 91 37 66 = [302] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row48410 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 943 → positive (val t A B rest) [383, 393] := by
  intro hv
  have hr : Selector.realizes t A B 11 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 943) (rev := false) (d := 11) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 234 47 91 33 74 = [383, 393] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row48418 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 943 → positive (val t A B rest) [235, 238, 241] := by
  intro hv
  have hr : Selector.realizes t A B 11 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 943) (rev := false) (d := 11) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 234 47 91 7 72 = [235, 238, 241] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row48419 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 944 → positive (val t A B rest) [1, 4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 11 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 944) (rev := true) (d := 11) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 91 7 72 = [1, 4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row48420 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 943 → positive (val t A B rest) [236, 239, 242] := by
  intro hv
  have hr : Selector.realizes t A B 11 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 943) (rev := false) (d := 11) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 234 47 91 7 80 = [236, 239, 242] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row48421 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 944 → positive (val t A B rest) [2, 5, 8] := by
  intro hv
  have hr : Selector.realizes t B A 11 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 944) (rev := true) (d := 11) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 91 7 80 = [2, 5, 8] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row48423 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 944 → positive (val t A B rest) [11, 12, 13] := by
  intro hv
  have hr : Selector.realizes t B A 11 36 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 944) (rev := true) (d := 11) (i := 36) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 91 36 11 = [11, 12, 13] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row48617 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 946 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 946) (rev := true) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 107 7 104 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row48620 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 945 → positive (val t A B rest) [270] := by
  intro hv
  have hr : Selector.realizes t A B 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 945) (rev := false) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 234 31 107 3 104 = [270] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row48622 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 945 → positive (val t A B rest) [236, 237] := by
  intro hv
  have hr : Selector.realizes t A B 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 945) (rev := false) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 234 31 107 7 40 = [236, 237] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row48624 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 945 → positive (val t A B rest) [238, 241] := by
  intro hv
  have hr : Selector.realizes t A B 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 945) (rev := false) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 234 31 107 7 72 = [238, 241] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row48636 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 945 → positive (val t A B rest) [333, 344] := by
  intro hv
  have hr : Selector.realizes t A B 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 945) (rev := false) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 234 31 107 6 104 = [333, 344] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row48640 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 945 → positive (val t A B rest) [296, 437] := by
  intro hv
  have hr : Selector.realizes t A B 11 20 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 945) (rev := false) (d := 11) (i := 20) (by decide) rfl).mp hv
  have h : rowsFast raw 234 31 107 18 104 = [296, 437] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row48808 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 947 → positive (val t A B rest) [235] := by
  intro hv
  have hr : Selector.realizes t A B 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 947) (rev := false) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 234 15 123 7 104 = [235] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row48809 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 948 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 948) (rev := true) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 123 7 104 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row48811 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 948 → positive (val t A B rest) [5] := by
  intro hv
  have hr : Selector.realizes t B A 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 948) (rev := true) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 123 7 112 = [5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row48818 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 947 → positive (val t A B rest) [236, 237] := by
  intro hv
  have hr : Selector.realizes t A B 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 947) (rev := false) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 234 15 123 7 40 = [236, 237] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row48822 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 947 → positive (val t A B rest) [238, 241] := by
  intro hv
  have hr : Selector.realizes t A B 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 947) (rev := false) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 234 15 123 7 72 = [238, 241] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row48838 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 947 → positive (val t A B rest) [333, 344] := by
  intro hv
  have hr : Selector.realizes t A B 11 4 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 947) (rev := false) (d := 11) (i := 4) (by decide) rfl).mp hv
  have h : rowsFast raw 234 15 123 6 104 = [333, 344] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row49026 (agree : Realizes G t 35616) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [933, 935, 937, 939, 941, 943, 945, 947] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 11, ∀ j ∉ Joint.decode 11, Census.bit 35616 i j = true →
      (112 : Nat).testBit i.val ≠ (112 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 11) :=
    ⟨by decide,fun i => (112 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 11).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 11 →
      (univ \ Joint.decode 11).min' (by decide) ∈ J →
      ∃ i ∈ ([116, 100, 84, 68, 52, 36, 20, 4] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 933) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 933) (rev := false) (d := 11) (i := 116) (by decide) rfl).mpr
      (show Selector.realizes t A B 11 116 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 935) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 935) (rev := false) (d := 11) (i := 100) (by decide) rfl).mpr
      (show Selector.realizes t A B 11 100 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 937) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 937) (rev := false) (d := 11) (i := 84) (by decide) rfl).mpr
      (show Selector.realizes t A B 11 84 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 939) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 939) (rev := false) (d := 11) (i := 68) (by decide) rfl).mpr
      (show Selector.realizes t A B 11 68 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 941) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 941) (rev := false) (d := 11) (i := 52) (by decide) rfl).mpr
      (show Selector.realizes t A B 11 52 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 943) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 943) (rev := false) (d := 11) (i := 36) (by decide) rfl).mpr
      (show Selector.realizes t A B 11 36 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 945) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 945) (rev := false) (d := 11) (i := 20) (by decide) rfl).mpr
      (show Selector.realizes t A B 11 20 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 947) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 947) (rev := false) (d := 11) (i := 4) (by decide) rfl).mpr
      (show Selector.realizes t A B 11 4 from ⟨z,hi⟩)

theorem row49027 (agree : Realizes G t 35616) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [934, 936, 938, 940, 942, 944, 946, 948] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 11, ∀ j ∉ Joint.decode 11, Census.bit 35616 i j = true →
      (112 : Nat).testBit i.val ≠ (112 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 11) :=
    ⟨by decide,fun i => (112 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 11).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 11 →
      (univ \ Joint.decode 11).min' (by decide) ∈ J →
      ∃ i ∈ ([116, 100, 84, 68, 52, 36, 20, 4] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 934) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 934) (rev := true) (d := 11) (i := 116) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 116 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 936) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 936) (rev := true) (d := 11) (i := 100) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 100 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 938) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 938) (rev := true) (d := 11) (i := 84) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 84 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 940) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 940) (rev := true) (d := 11) (i := 68) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 68 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 942) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 942) (rev := true) (d := 11) (i := 52) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 52 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 944) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 944) (rev := true) (d := 11) (i := 36) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 36 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 946) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 946) (rev := true) (d := 11) (i := 20) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 20 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 948) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 948) (rev := true) (d := 11) (i := 4) (by decide) rfl).mpr
      (show Selector.realizes t B A 11 4 from ⟨z,hi⟩)

theorem row49028 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 949 → positive (val t A B rest) [235] := by
  intro hv
  have hr : Selector.realizes t A B 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 949) (rev := false) (d := 7) (i := 120) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 7 104 7 = [235] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row49029 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 950 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 950) (rev := true) (d := 7) (i := 120) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 7 104 7 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row49030 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 949 → positive (val t A B rest) [239] := by
  intro hv
  have hr : Selector.realizes t A B 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 949) (rev := false) (d := 7) (i := 120) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 7 112 7 = [239] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row49031 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 950 → positive (val t A B rest) [5] := by
  intro hv
  have hr : Selector.realizes t B A 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 950) (rev := true) (d := 7) (i := 120) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 7 112 7 = [5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row49033 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 950 → positive (val t A B rest) [9] := by
  intro hv
  have hr : Selector.realizes t B A 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 950) (rev := true) (d := 7) (i := 120) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 7 96 7 = [9] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row49034 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 949 → positive (val t A B rest) [236, 237] := by
  intro hv
  have hr : Selector.realizes t A B 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 949) (rev := false) (d := 7) (i := 120) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 7 40 7 = [236, 237] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row49036 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 949 → positive (val t A B rest) [238, 240] := by
  intro hv
  have hr : Selector.realizes t A B 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 949) (rev := false) (d := 7) (i := 120) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 7 48 7 = [238, 240] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row49037 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 950 → positive (val t A B rest) [4, 6] := by
  intro hv
  have hr : Selector.realizes t B A 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 950) (rev := true) (d := 7) (i := 120) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 7 48 7 = [4, 6] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row49038 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 949 → positive (val t A B rest) [238, 241] := by
  intro hv
  have hr : Selector.realizes t A B 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 949) (rev := false) (d := 7) (i := 120) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 7 72 7 = [238, 241] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row49041 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 950 → positive (val t A B rest) [2, 8] := by
  intro hv
  have hr : Selector.realizes t B A 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 950) (rev := true) (d := 7) (i := 120) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 7 80 7 = [2, 8] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row49050 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 949 → positive (val t A B rest) [333, 344] := by
  intro hv
  have hr : Selector.realizes t A B 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 949) (rev := false) (d := 7) (i := 120) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 7 104 6 = [333, 344] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row49055 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 950 → positive (val t A B rest) [3, 6, 10] := by
  intro hv
  have hr : Selector.realizes t B A 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 950) (rev := true) (d := 7) (i := 120) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 7 64 7 = [3, 6, 10] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row49057 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 950 → positive (val t A B rest) [7, 8, 10] := by
  intro hv
  have hr : Selector.realizes t B A 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 950) (rev := true) (d := 7) (i := 120) (by decide) rfl).mp hv
  have h : rowsFast raw 0 127 7 32 7 = [7, 8, 10] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row49068 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 949 → positive (val t A B rest) [319, 320, 321] := by
  intro hv
  have hr : Selector.realizes t A B 7 120 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 949) (rev := false) (d := 7) (i := 120) (by decide) rfl).mp hv
  have h : rowsFast raw 234 127 7 41 6 = [319, 320, 321] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row49184 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 951 → positive (val t A B rest) [235] := by
  intro hv
  have hr : Selector.realizes t A B 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 951) (rev := false) (d := 7) (i := 104) (by decide) rfl).mp hv
  have h : rowsFast raw 234 111 23 104 7 = [235] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row49185 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 952 → positive (val t A B rest) [1] := by
  intro hv
  have hr : Selector.realizes t B A 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 952) (rev := true) (d := 7) (i := 104) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 23 104 7 = [1] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row49192 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 951 → positive (val t A B rest) [270] := by
  intro hv
  have hr : Selector.realizes t A B 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 951) (rev := false) (d := 7) (i := 104) (by decide) rfl).mp hv
  have h : rowsFast raw 234 111 23 104 3 = [270] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row49194 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 951 → positive (val t A B rest) [236, 237] := by
  intro hv
  have hr : Selector.realizes t A B 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 951) (rev := false) (d := 7) (i := 104) (by decide) rfl).mp hv
  have h : rowsFast raw 234 111 23 40 7 = [236, 237] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row49196 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 951 → positive (val t A B rest) [238, 241] := by
  intro hv
  have hr : Selector.realizes t A B 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 951) (rev := false) (d := 7) (i := 104) (by decide) rfl).mp hv
  have h : rowsFast raw 234 111 23 72 7 = [238, 241] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row49211 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 952 → positive (val t A B rest) [62, 73] := by
  intro hv
  have hr : Selector.realizes t B A 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 952) (rev := true) (d := 7) (i := 104) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 23 104 5 = [62, 73] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row49212 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 951 → positive (val t A B rest) [333, 344] := by
  intro hv
  have hr : Selector.realizes t A B 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 951) (rev := false) (d := 7) (i := 104) (by decide) rfl).mp hv
  have h : rowsFast raw 234 111 23 104 6 = [333, 344] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row49231 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 952 → positive (val t A B rest) [48, 51, 54] := by
  intro hv
  have hr : Selector.realizes t B A 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 952) (rev := true) (d := 7) (i := 104) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 23 74 5 = [48, 51, 54] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row49235 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 952 → positive (val t A B rest) [85, 86, 87] := by
  intro hv
  have hr : Selector.realizes t B A 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 952) (rev := true) (d := 7) (i := 104) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 23 41 6 = [85, 86, 87] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row49236 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 951 → positive (val t A B rest) [329, 332, 335] := by
  intro hv
  have hr : Selector.realizes t A B 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 951) (rev := false) (d := 7) (i := 104) (by decide) rfl).mp hv
  have h : rowsFast raw 234 111 23 70 17 = [329, 332, 335] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row49237 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 952 → positive (val t A B rest) [95, 98, 101] := by
  intro hv
  have hr : Selector.realizes t B A 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 952) (rev := true) (d := 7) (i := 104) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 23 70 17 = [95, 98, 101] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row49238 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 951 → positive (val t A B rest) [356, 357, 358] := by
  intro hv
  have hr : Selector.realizes t A B 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 951) (rev := false) (d := 7) (i := 104) (by decide) rfl).mp hv
  have h : rowsFast raw 234 111 23 41 18 = [356, 357, 358] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row49239 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 952 → positive (val t A B rest) [122, 123, 124] := by
  intro hv
  have hr : Selector.realizes t B A 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 952) (rev := true) (d := 7) (i := 104) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 23 41 18 = [122, 123, 124] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row49253 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 952 → positive (val t A B rest) [132, 133, 134, 135] := by
  intro hv
  have hr : Selector.realizes t B A 7 104 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 952) (rev := true) (d := 7) (i := 104) (by decide) rfl).mp hv
  have h : rowsFast raw 0 111 23 41 2 = [132, 133, 134, 135] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row49402 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 953 → positive (val t A B rest) [282] := by
  intro hv
  have hr : Selector.realizes t A B 7 88 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 953) (rev := false) (d := 7) (i := 88) (by decide) rfl).mp hv
  have h : rowsFast raw 234 95 39 74 37 = [282] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row49403 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 954 → positive (val t A B rest) [48] := by
  intro hv
  have hr : Selector.realizes t B A 7 88 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 954) (rev := true) (d := 7) (i := 88) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 39 74 37 = [48] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row49405 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 954 → positive (val t A B rest) [58] := by
  intro hv
  have hr : Selector.realizes t B A 7 88 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 954) (rev := true) (d := 7) (i := 88) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 39 82 37 = [58] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row49428 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 953 → positive (val t A B rest) [235, 238, 241] := by
  intro hv
  have hr : Selector.realizes t A B 7 88 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 953) (rev := false) (d := 7) (i := 88) (by decide) rfl).mp hv
  have h : rowsFast raw 234 95 39 72 7 = [235, 238, 241] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row49429 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 954 → positive (val t A B rest) [1, 4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 7 88 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 954) (rev := true) (d := 7) (i := 88) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 39 72 7 = [1, 4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row49430 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 953 → positive (val t A B rest) [236, 239, 242] := by
  intro hv
  have hr : Selector.realizes t A B 7 88 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 953) (rev := false) (d := 7) (i := 88) (by decide) rfl).mp hv
  have h : rowsFast raw 234 95 39 80 7 = [236, 239, 242] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row49431 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 954 → positive (val t A B rest) [2, 5, 8] := by
  intro hv
  have hr : Selector.realizes t B A 7 88 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 954) (rev := true) (d := 7) (i := 88) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 39 80 7 = [2, 5, 8] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row49442 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 953 → positive (val t A B rest) [319, 329, 339] := by
  intro hv
  have hr : Selector.realizes t A B 7 88 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 953) (rev := false) (d := 7) (i := 88) (by decide) rfl).mp hv
  have h : rowsFast raw 234 95 39 70 33 = [319, 329, 339] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row49443 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 954 → positive (val t A B rest) [85, 95, 105] := by
  intro hv
  have hr : Selector.realizes t B A 7 88 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 954) (rev := true) (d := 7) (i := 88) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 39 70 33 = [85, 95, 105] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row49448 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 953 → positive (val t A B rest) [237, 240, 243, 244] := by
  intro hv
  have hr : Selector.realizes t A B 7 88 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 953) (rev := false) (d := 7) (i := 88) (by decide) rfl).mp hv
  have h : rowsFast raw 234 95 39 64 7 = [237, 240, 243, 244] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row49449 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 954 → positive (val t A B rest) [3, 6, 9, 10] := by
  intro hv
  have hr : Selector.realizes t B A 7 88 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 954) (rev := true) (d := 7) (i := 88) (by decide) rfl).mp hv
  have h : rowsFast raw 0 95 39 64 7 = [3, 6, 9, 10] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row49592 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 955 → positive (val t A B rest) [282] := by
  intro hv
  have hr : Selector.realizes t A B 7 72 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 955) (rev := false) (d := 7) (i := 72) (by decide) rfl).mp hv
  have h : rowsFast raw 234 79 55 74 37 = [282] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row49593 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 956 → positive (val t A B rest) [48] := by
  intro hv
  have hr : Selector.realizes t B A 7 72 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 956) (rev := true) (d := 7) (i := 72) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 55 74 37 = [48] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row49594 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 955 → positive (val t A B rest) [329] := by
  intro hv
  have hr : Selector.realizes t A B 7 72 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 955) (rev := false) (d := 7) (i := 72) (by decide) rfl).mp hv
  have h : rowsFast raw 234 79 55 70 49 = [329] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row49595 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 956 → positive (val t A B rest) [95] := by
  intro hv
  have hr : Selector.realizes t B A 7 72 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 956) (rev := true) (d := 7) (i := 72) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 55 70 49 = [95] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row49614 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 955 → positive (val t A B rest) [319, 339] := by
  intro hv
  have hr : Selector.realizes t A B 7 72 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 955) (rev := false) (d := 7) (i := 72) (by decide) rfl).mp hv
  have h : rowsFast raw 234 79 55 70 33 = [319, 339] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row49615 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 956 → positive (val t A B rest) [85, 105] := by
  intro hv
  have hr : Selector.realizes t B A 7 72 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 956) (rev := true) (d := 7) (i := 72) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 55 70 33 = [85, 105] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row49630 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 955 → positive (val t A B rest) [238, 239, 240] := by
  intro hv
  have hr : Selector.realizes t A B 7 72 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 955) (rev := false) (d := 7) (i := 72) (by decide) rfl).mp hv
  have h : rowsFast raw 234 79 55 7 48 = [238, 239, 240] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row49631 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 956 → positive (val t A B rest) [4, 5, 6] := by
  intro hv
  have hr : Selector.realizes t B A 7 72 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 956) (rev := true) (d := 7) (i := 72) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 55 7 48 = [4, 5, 6] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row49632 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 955 → positive (val t A B rest) [235, 238, 241] := by
  intro hv
  have hr : Selector.realizes t A B 7 72 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 955) (rev := false) (d := 7) (i := 72) (by decide) rfl).mp hv
  have h : rowsFast raw 234 79 55 72 7 = [235, 238, 241] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row49633 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 956 → positive (val t A B rest) [1, 4, 7] := by
  intro hv
  have hr : Selector.realizes t B A 7 72 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 956) (rev := true) (d := 7) (i := 72) (by decide) rfl).mp hv
  have h : rowsFast raw 0 79 55 72 7 = [1, 4, 7] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row49829 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 958 → positive (val t A B rest) [85] := by
  intro hv
  have hr : Selector.realizes t B A 7 56 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 958) (rev := true) (d := 7) (i := 56) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 71 41 70 = [85] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row49831 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 958 → positive (val t A B rest) [95] := by
  intro hv
  have hr : Selector.realizes t B A 7 56 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 958) (rev := true) (d := 7) (i := 56) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 71 49 70 = [95] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row49833 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 958 → positive (val t A B rest) [105] := by
  intro hv
  have hr : Selector.realizes t B A 7 56 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 958) (rev := true) (d := 7) (i := 56) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 71 33 70 = [105] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row49836 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 957 → positive (val t A B rest) [322, 325] := by
  intro hv
  have hr : Selector.realizes t A B 7 56 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 957) (rev := false) (d := 7) (i := 56) (by decide) rfl).mp hv
  have h : rowsFast raw 234 63 71 9 70 = [322, 325] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row49854 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 957 → positive (val t A B rest) [235, 236, 237] := by
  intro hv
  have hr : Selector.realizes t A B 7 56 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 957) (rev := false) (d := 7) (i := 56) (by decide) rfl).mp hv
  have h : rowsFast raw 234 63 71 40 7 = [235, 236, 237] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row49855 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 958 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 7 56 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 958) (rev := true) (d := 7) (i := 56) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 71 40 7 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row49856 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 957 → positive (val t A B rest) [238, 239, 240] := by
  intro hv
  have hr : Selector.realizes t A B 7 56 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 957) (rev := false) (d := 7) (i := 56) (by decide) rfl).mp hv
  have h : rowsFast raw 234 63 71 48 7 = [238, 239, 240] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row49857 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 958 → positive (val t A B rest) [4, 5, 6] := by
  intro hv
  have hr : Selector.realizes t B A 7 56 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 958) (rev := true) (d := 7) (i := 56) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 71 48 7 = [4, 5, 6] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row49874 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 957 → positive (val t A B rest) [241, 242, 243, 244] := by
  intro hv
  have hr : Selector.realizes t A B 7 56 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 957) (rev := false) (d := 7) (i := 56) (by decide) rfl).mp hv
  have h : rowsFast raw 234 63 71 32 7 = [241, 242, 243, 244] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row49875 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 958 → positive (val t A B rest) [7, 8, 9, 10] := by
  intro hv
  have hr : Selector.realizes t B A 7 56 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 958) (rev := true) (d := 7) (i := 56) (by decide) rfl).mp hv
  have h : rowsFast raw 0 63 71 32 7 = [7, 8, 9, 10] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row50019 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 960 → positive (val t A B rest) [58] := by
  intro hv
  have hr : Selector.realizes t B A 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 960) (rev := true) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 87 37 82 = [58] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row50021 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 960 → positive (val t A B rest) [85] := by
  intro hv
  have hr : Selector.realizes t B A 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 960) (rev := true) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 87 41 70 = [85] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row50023 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 960 → positive (val t A B rest) [122] := by
  intro hv
  have hr : Selector.realizes t B A 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 960) (rev := true) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 87 41 82 = [122] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row50025 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 960 → positive (val t A B rest) [132] := by
  intro hv
  have hr : Selector.realizes t B A 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 960) (rev := true) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 87 41 66 = [132] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row50038 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 959 → positive (val t A B rest) [322, 325] := by
  intro hv
  have hr : Selector.realizes t A B 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 959) (rev := false) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 234 47 87 9 70 = [322, 325] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row50056 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 959 → positive (val t A B rest) [235, 236, 237] := by
  intro hv
  have hr : Selector.realizes t A B 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 959) (rev := false) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 234 47 87 40 7 = [235, 236, 237] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row50057 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 960 → positive (val t A B rest) [1, 2, 3] := by
  intro hv
  have hr : Selector.realizes t B A 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 960) (rev := true) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 87 40 7 = [1, 2, 3] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row50058 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 959 → positive (val t A B rest) [236, 239, 242] := by
  intro hv
  have hr : Selector.realizes t A B 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 959) (rev := false) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 234 47 87 7 80 = [236, 239, 242] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row50059 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 960 → positive (val t A B rest) [2, 5, 8] := by
  intro hv
  have hr : Selector.realizes t B A 7 40 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 960) (rev := true) (d := 7) (i := 40) (by decide) rfl).mp hv
  have h : rowsFast raw 0 47 87 7 80 = [2, 5, 8] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row50254 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 961 → positive (val t A B rest) [245] := by
  intro hv
  have hr : Selector.realizes t A B 7 24 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 961) (rev := false) (d := 7) (i := 24) (by decide) rfl).mp hv
  have h : rowsFast raw 234 31 103 11 100 = [245] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row50255 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 962 → positive (val t A B rest) [11] := by
  intro hv
  have hr : Selector.realizes t B A 7 24 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 962) (rev := true) (d := 7) (i := 24) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 103 11 100 = [11] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row50256 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 961 → positive (val t A B rest) [255] := by
  intro hv
  have hr : Selector.realizes t A B 7 24 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 961) (rev := false) (d := 7) (i := 24) (by decide) rfl).mp hv
  have h : rowsFast raw 234 31 103 19 100 = [255] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row50257 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 962 → positive (val t A B rest) [21] := by
  intro hv
  have hr : Selector.realizes t B A 7 24 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 962) (rev := true) (d := 7) (i := 24) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 103 19 100 = [21] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row50258 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 961 → positive (val t A B rest) [265] := by
  intro hv
  have hr : Selector.realizes t A B 7 24 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 961) (rev := false) (d := 7) (i := 24) (by decide) rfl).mp hv
  have h : rowsFast raw 234 31 103 3 100 = [265] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row50259 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 962 → positive (val t A B rest) [31] := by
  intro hv
  have hr : Selector.realizes t B A 7 24 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 962) (rev := true) (d := 7) (i := 24) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 103 3 100 = [31] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row50275 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 962 → positive (val t A B rest) [153, 164] := by
  intro hv
  have hr : Selector.realizes t B A 7 24 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 962) (rev := true) (d := 7) (i := 24) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 103 10 100 = [153, 164] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row50280 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 961 → positive (val t A B rest) [235, 239, 243] := by
  intro hv
  have hr : Selector.realizes t A B 7 24 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 961) (rev := false) (d := 7) (i := 24) (by decide) rfl).mp hv
  have h : rowsFast raw 234 31 103 7 96 = [235, 239, 243] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row50281 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 962 → positive (val t A B rest) [1, 5, 9] := by
  intro hv
  have hr : Selector.realizes t B A 7 24 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 962) (rev := true) (d := 7) (i := 24) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 103 7 96 = [1, 5, 9] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row50292 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 961 → positive (val t A B rest) [319, 322, 325] := by
  intro hv
  have hr : Selector.realizes t A B 7 24 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 961) (rev := false) (d := 7) (i := 24) (by decide) rfl).mp hv
  have h : rowsFast raw 234 31 103 9 70 = [319, 322, 325] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row50297 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 962 → positive (val t A B rest) [137, 181, 216] := by
  intro hv
  have hr : Selector.realizes t B A 7 24 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 962) (rev := true) (d := 7) (i := 24) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 103 2 100 = [137, 181, 216] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row50299 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 962 → positive (val t A B rest) [164, 198, 216] := by
  intro hv
  have hr : Selector.realizes t B A 7 24 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 962) (rev := true) (d := 7) (i := 24) (by decide) rfl).mp hv
  have h : rowsFast raw 0 31 103 1 100 = [164, 198, 216] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row50446 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 963 → positive (val t A B rest) [239] := by
  intro hv
  have hr : Selector.realizes t A B 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 963) (rev := false) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 234 15 119 7 112 = [239] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row50447 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 964 → positive (val t A B rest) [5] := by
  intro hv
  have hr : Selector.realizes t B A 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 964) (rev := true) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 119 7 112 = [5] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row50448 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 963 → positive (val t A B rest) [245] := by
  intro hv
  have hr : Selector.realizes t A B 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 963) (rev := false) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 234 15 119 11 100 = [245] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row50449 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 964 → positive (val t A B rest) [11] := by
  intro hv
  have hr : Selector.realizes t B A 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 964) (rev := true) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 119 11 100 = [11] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row50456 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 963 → positive (val t A B rest) [238, 240] := by
  intro hv
  have hr : Selector.realizes t A B 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 963) (rev := false) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 234 15 119 7 48 = [238, 240] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row50457 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 964 → positive (val t A B rest) [4, 6] := by
  intro hv
  have hr : Selector.realizes t B A 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 964) (rev := true) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 119 7 48 = [4, 6] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row50459 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 964 → positive (val t A B rest) [2, 8] := by
  intro hv
  have hr : Selector.realizes t B A 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 964) (rev := true) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 119 7 80 = [2, 8] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row50460 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 963 → positive (val t A B rest) [235, 243] := by
  intro hv
  have hr : Selector.realizes t A B 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 963) (rev := false) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 234 15 119 7 96 = [235, 243] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row50461 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 964 → positive (val t A B rest) [1, 9] := by
  intro hv
  have hr : Selector.realizes t B A 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 964) (rev := true) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 119 7 96 = [1, 9] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row50478 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 963 → positive (val t A B rest) [323, 376] := by
  intro hv
  have hr : Selector.realizes t A B 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 963) (rev := false) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 234 15 119 9 112 = [323, 376] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row50482 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 963 → positive (val t A B rest) [286, 403] := by
  intro hv
  have hr : Selector.realizes t A B 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 963) (rev := false) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 234 15 119 10 112 = [286, 403] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row50496 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 963 → positive (val t A B rest) [319, 322, 325] := by
  intro hv
  have hr : Selector.realizes t A B 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 963) (rev := false) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 234 15 119 9 70 = [319, 322, 325] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  exact (Membership.right k hk).mpr hm

theorem row50497 (agree : Realizes G t 35616) (rest : Nat → Prop) :
    val t A B rest 964 → positive (val t A B rest) [85, 88, 91] := by
  intro hv
  have hr : Selector.realizes t B A 7 8 :=
    (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 964) (rev := true) (d := 7) (i := 8) (by decide) rfl).mp hv
  have h : rowsFast raw 0 15 119 9 70 = [85, 88, 91] := by decide +kernel
  rw [← h]
  refine forceFast agree checked matched bounded _ ?_ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) hr
  intro k hk hm
  rw [Nat.zero_add]; exact (Membership.left k hk).mpr hm

theorem row50664 (agree : Realizes G t 35616) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [949, 951, 953, 955, 957, 959, 961, 963] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 7, ∀ j ∉ Joint.decode 7, Census.bit 35616 i j = true →
      (112 : Nat).testBit i.val ≠ (112 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 7) :=
    ⟨by decide,fun i => (112 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).1
  have nh : (univ \ Joint.decode 7).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 7 →
      (univ \ Joint.decode 7).min' (by decide) ∈ J →
      ∃ i ∈ ([120, 104, 88, 72, 56, 40, 24, 8] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 949) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 949) (rev := false) (d := 7) (i := 120) (by decide) rfl).mpr
      (show Selector.realizes t A B 7 120 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 951) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 951) (rev := false) (d := 7) (i := 104) (by decide) rfl).mpr
      (show Selector.realizes t A B 7 104 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 953) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 953) (rev := false) (d := 7) (i := 88) (by decide) rfl).mpr
      (show Selector.realizes t A B 7 88 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 955) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 955) (rev := false) (d := 7) (i := 72) (by decide) rfl).mpr
      (show Selector.realizes t A B 7 72 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 957) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 957) (rev := false) (d := 7) (i := 56) (by decide) rfl).mpr
      (show Selector.realizes t A B 7 56 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 959) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 959) (rev := false) (d := 7) (i := 40) (by decide) rfl).mpr
      (show Selector.realizes t A B 7 40 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 961) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 961) (rev := false) (d := 7) (i := 24) (by decide) rfl).mpr
      (show Selector.realizes t A B 7 24 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 963) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 963) (rev := false) (d := 7) (i := 8) (by decide) rfl).mpr
      (show Selector.realizes t A B 7 8 from ⟨z,hi⟩)

theorem row50665 (agree : Realizes G t 35616) (rest : Nat → Prop)
    (lit : Literature G) (crit : SevenColour.CriticalAt 6 G)
    (sep : G.Separated A B) (cut : ∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B)
    (ha : 2 ≤ A.card) (hb : 2 ≤ B.card) :
    positive (val t A B rest) [950, 952, 954, 956, 958, 960, 962, 964] := by
  obtain ⟨models⟩ := both_sides t lit crit sep cut ha hb
  have test : ∀ i ∉ Joint.decode 7, ∀ j ∉ Joint.decode 7, Census.bit 35616 i j = true →
      (112 : Nat).testBit i.val ≠ (112 : Nat).testBit j.val := by decide +kernel
  have el : Eligible G t (Joint.decode 7) :=
    ⟨by decide,fun i => (112 : Nat).testBit i.val,fun i hi j hj h => test i hi j hj ((agree i j).mpr h)⟩
  let z := (models _ el).2
  have nh : (univ \ Joint.decode 7).Nonempty := by decide
  have cover : ∀ J : Labels, J ⊆ univ \ Joint.decode 7 →
      (univ \ Joint.decode 7).min' (by decide) ∈ J →
      ∃ i ∈ ([120, 104, 88, 72, 56, 40, 24, 8] : List Nat), J = Joint.decode i := by decide +kernel
  obtain ⟨i,mi,hi⟩ := cover z.I z.sub (z.least nh)
  simp at mi
  rcases mi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · refine positive_of_mem (i := 950) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 950) (rev := true) (d := 7) (i := 120) (by decide) rfl).mpr
      (show Selector.realizes t B A 7 120 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 952) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 952) (rev := true) (d := 7) (i := 104) (by decide) rfl).mpr
      (show Selector.realizes t B A 7 104 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 954) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 954) (rev := true) (d := 7) (i := 88) (by decide) rfl).mpr
      (show Selector.realizes t B A 7 88 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 956) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 956) (rev := true) (d := 7) (i := 72) (by decide) rfl).mpr
      (show Selector.realizes t B A 7 72 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 958) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 958) (rev := true) (d := 7) (i := 56) (by decide) rfl).mpr
      (show Selector.realizes t B A 7 56 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 960) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 960) (rev := true) (d := 7) (i := 40) (by decide) rfl).mpr
      (show Selector.realizes t B A 7 40 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 962) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 962) (rev := true) (d := 7) (i := 24) (by decide) rfl).mpr
      (show Selector.realizes t B A 7 24 from ⟨z,hi⟩)
  · refine positive_of_mem (i := 964) (by decide) ?_
    exact (Selector.meaning (ps := ps) (key := lookup) (rest := rest) (t := t) (A := A) (B := B)
      (id := 964) (rev := true) (d := 7) (i := 8) (by decide) rfl).mpr
      (show Selector.realizes t B A 7 8 from ⟨z,hi⟩)

#print axioms matched
end Section6Pilot.Attach35616
